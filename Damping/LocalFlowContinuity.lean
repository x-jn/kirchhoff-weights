module

public import Damping.LocalModes

@[expose] public section

/-!
# Uniform dependence on all modal parameters

For a continuous prescribed coefficient, varying the squared frequency,
damping and initial values gives a continuous map into the space of entire
trajectories on a compact interval with the uniform norm.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

namespace Damping.Local.Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {a b : ℝ} {c : ℝ → ℝ}

/-- Joint continuity in time and parameters, without differentiating the
coefficient or the dependence of friction on frequency. -/
theorem continuous_flow (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) :
    Continuous fun q : Params E × Icc a b => flow hab hc q.1 q.2 := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M : ℝ≥0 := ⟨max R 0, le_max_right _ _⟩
  have hM (t : ℝ) (ht : t ∈ Icc a b) : ‖c t‖ ≤ M := (hR t ht).trans (le_max_left _ _)
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  have hp := continuousOn_flow hab hc p.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  let K := fun q : Params E × Icc a b => (bound q.1.1 q.1.2.1 M : ℝ)
  let ε := fun q : Params E × Icc a b =>
    (‖p.1.1 - q.1.1‖ * (M : ℝ) + ‖p.1.2.1 - q.1.2.1‖) * B
  let G := fun q : Params E × Icc a b =>
    gronwallBound (dist q.1.2.2 p.1.2.2) (K q) (ε q) (q.2 - a)
  have hK (q) : K q ≠ 0 := (bound_pos _ _ _).ne'
  have hKc : Continuous K := by
    simp only [K, bound, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, coe_nnNorm]
    fun_prop
  have hε : Continuous ε := by unfold ε; fun_prop
  have hG : Continuous G := by
    unfold G gronwallBound
    simp only [hK, ↓reduceIte]
    fun_prop
  let D := fun q : Params E × Icc a b => dist (flow hab hc p.1 q.2) (flow hab hc p.1 p.2)
  have hD : Continuous D := (hp.domRestrict.comp continuous_snd).dist continuous_const
  have hzero : G p + D p = 0 := by simp [G, D, ε, gronwallBound_ε0_δ0]
  have hbound (q : Params E × Icc a b) :
      dist (flow hab hc q.1 q.2) (flow hab hc p.1 p.2) ≤ G q + D q :=
    (dist_triangle (flow hab hc q.1 q.2) (flow hab hc p.1 q.2) (flow hab hc p.1 p.2)).trans
      (add_le_add (flow_dist hab hc hM p.1 q.1 hB _ q.2.2) le_rfl)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) hbound
  rw [← hzero]
  exact (hG.add hD).tendsto p

/-- The trajectory as a point of a space of continuous functions. -/
def path (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (p : Params E) :
    C(Icc a b, E × E) :=
  ⟨_, (continuousOn_flow hab hc p).domRestrict⟩

theorem continuous_path (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) :
    Continuous (path (E := E) hab hc) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_flow hab hc)

theorem measurable_paths {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    {ω g : Y → ℝ} {u₀ v₀ : Y → E} (hω : Measurable ω) (hg : Measurable g)
    (hu : AEStronglyMeasurable u₀ ν) (hv : AEStronglyMeasurable v₀ ν) :
    AEStronglyMeasurable (fun y => path hab hc (ω y ^ 2, 2 * g y, u₀ y, v₀ y)) ν :=
  (continuous_path hab hc).comp_aestronglyMeasurable
    ((hω.pow_const 2).aestronglyMeasurable.prodMk
      ((hg.const_mul 2).aestronglyMeasurable.prodMk (hu.prodMk hv)))

end Damping.Local.Linear
