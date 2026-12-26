module

public import Damping.LocalLinear

@[expose] public section

/-!
# Modal evolution and measurable dependence

The vector field uses independent spring and friction parameters. Continuous
dependence in those parameters suffices for measurable spectral data, even
for a merely Borel multiplier. No inverse frequency occurs.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped NNReal Topology

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b : ℝ} {c : ℝ → ℝ}

namespace Linear

/-- Here k is the squared frequency and d is twice the friction. -/
def field (k d C : ℝ) (z : E × E) : E × E :=
  (z.2, (-(k * C)) • z.1 - d • z.2)

def bound (k d : ℝ) (M : ℝ≥0) : ℝ≥0 := 1 + ‖k‖₊ * M + ‖d‖₊

theorem bound_pos (k d : ℝ) (M : ℝ≥0) : 0 < (bound k d M : ℝ) := by
  simp [bound]
  positivity

theorem lipschitz {M : ℝ≥0} {C : ℝ} (hC : ‖C‖ ≤ M) (k d : ℝ) :
    LipschitzWith (bound k d M) (field (E := E) k d C) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : ‖x.1 - y.1‖ ≤ dist x y := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hy : ‖x.2 - y.2‖ ≤ dist x y := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hB : (bound k d M : ℝ) = 1 + ‖k‖ * (M : ℝ) + ‖d‖ := by simp [bound]
  rw [Prod.dist_eq, hB]
  apply max_le
  · change dist x.2 y.2 ≤ _
    rw [dist_eq_norm]
    exact hy.trans (le_mul_of_one_le_left dist_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (norm_nonneg d)))
  · change dist ((-(k * C)) • x.1 - d • x.2) ((-(k * C)) • y.1 - d • y.2) ≤ _
    rw [dist_eq_norm, sub_sub_sub_comm, ← smul_sub, ← smul_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_neg, norm_mul, add_mul, add_mul]
    exact add_le_add ((mul_le_mul (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) hx
      (norm_nonneg _) (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

theorem perturbation {M : ℝ≥0} {C k k' d d' B : ℝ} {z : E × E}
    (hC : ‖C‖ ≤ M) (hz : ‖z‖ ≤ B) :
    dist (field k d C z) (field k' d' C z) ≤
      (‖k - k'‖ * (M : ℝ) + ‖d - d'‖) * B := by
  have hx : ‖z.1‖ ≤ B := (norm_fst_le z).trans hz
  have hy : ‖z.2‖ ≤ B := (norm_snd_le z).trans hz
  have hB := (norm_nonneg z).trans hz
  simp only [field, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [dist_eq_norm, sub_sub_sub_comm, ← sub_smul, ← sub_smul,
    ← neg_sub', ← sub_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, norm_mul, add_mul]
  gcongr

variable [CompleteSpace E]

private theorem uniform_bound (hc : ContinuousOn c (Icc a b)) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖c t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨⟨max M 0, le_max_right _ _⟩, fun t ht => (hM t ht).trans (le_max_left _ _)⟩

abbrev Params (E : Type*) := ℝ × ℝ × (E × E)

theorem exists_flow (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (p : Params E) :
    ∃ z : ℝ → E × E, z a = p.2.2 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (field p.1 p.2.1 (c t) (z t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := uniform_bound hc
  apply homogeneous_flow (f := fun t => field p.1 p.2.1 (c t)) hab
    (fun t ht => lipschitz (hM t ht) p.1 p.2.1)
  · intro z
    unfold field
    fun_prop
  · intro t _
    simp [field]

/-- A family of solutions defined simultaneously for all parameters. -/
def flow (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (p : Params E) : ℝ → E × E :=
  (exists_flow hab hc p).choose

theorem flow_initial (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (p : Params E) :
    flow hab hc p a = p.2.2 :=
  (exists_flow hab hc p).choose_spec.1

theorem flow_deriv (hab : a ≤ b) (hc : ContinuousOn c (Icc a b)) (p : Params E)
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (flow hab hc p)
      (field p.1 p.2.1 (c t) (flow hab hc p t)) (Icc a b) t :=
  (exists_flow hab hc p).choose_spec.2 t ht

theorem continuousOn_flow (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (p : Params E) : ContinuousOn (flow hab hc p) (Icc a b) :=
  HasDerivWithinAt.continuousOn (flow_deriv hab hc p)

theorem flow_dist {M : ℝ≥0} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hM : ∀ s ∈ Icc a b, ‖c s‖ ≤ M)
    (p q : Params E) {B : ℝ} (hB : ∀ s ∈ Icc a b, ‖flow hab hc p s‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc a b) :
    dist (flow hab hc q t) (flow hab hc p t) ≤
      gronwallBound (dist q.2.2 p.2.2) (bound q.1 q.2.1 M)
        ((‖p.1 - q.1‖ * (M : ℝ) + ‖p.2.1 - q.2.1‖) * B) (t - a) := by
  rw [← zero_add ((‖p.1 - q.1‖ * (M : ℝ) + ‖p.2.1 - q.2.1‖) * B)]
  apply dist_le_of_approx_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun s => field q.1 q.2.1 (c s))
    (fun s hs => (lipschitz (hM s (Ico_subset_Icc_self hs)) _ _).lipschitzOnWith)
    (continuousOn_flow hab hc q)
    (fun s hs => right_deriv (flow_deriv hab hc q s (Ico_subset_Icc_self hs)) hs)
    (fun _ _ => le_of_eq (dist_self _)) (fun _ _ => trivial)
    (continuousOn_flow hab hc p)
    (fun s hs => right_deriv (flow_deriv hab hc p s (Ico_subset_Icc_self hs)) hs)
    (fun s hs => perturbation (hM s (Ico_subset_Icc_self hs)) (hB s (Ico_subset_Icc_self hs)))
    (fun _ _ => trivial) _ t ht
  simp [flow_initial]

theorem continuous_flow_apply (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) :
    Continuous (fun p : Params E => flow hab hc p t) := by
  obtain ⟨M, hM⟩ := uniform_bound hc
  refine continuous_iff_continuousAt.mpr ?_
  intro p
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_flow hab hc p)
  let K := fun q : Params E => (bound q.1 q.2.1 M : ℝ)
  let ε := fun q : Params E => (‖p.1 - q.1‖ * (M : ℝ) + ‖p.2.1 - q.2.1‖) * B
  let G := fun q : Params E => gronwallBound (dist q.2.2 p.2.2) (K q) (ε q) (t - a)
  have hK (q : Params E) : K q ≠ 0 := (bound_pos _ _ _).ne'
  have hKc : Continuous K := by
    simp only [K, bound, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, coe_nnNorm]
    fun_prop
  have hε : Continuous ε := by unfold ε; fun_prop
  have hG : Continuous G := by
    unfold G gronwallBound
    simp only [hK, ↓reduceIte]
    fun_prop
  have hzero : G p = 0 := by simp [G, ε, gronwallBound_ε0_δ0]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun q => flow_dist hab hc hM p q hB t ht)
  simpa only [hzero] using (hG.tendsto p)

end Linear

variable {ω g : ℝ} {u₀ v₀ : E} {u v w z : ℝ → E}

theorem IsModal.field_deriv (hu : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => (u s, v s))
      (Linear.field (ω ^ 2) (2 * g) (c t) (u t, v t)) (Icc a b) t := by
  have h := (hu.du t ht).prodMk (hu.dv t ht)
  rw [smul_smul, show -(ω * c t) * ω = -(ω ^ 2 * c t) by ring] at h
  exact h

theorem IsModal.unique (hu : IsModal (Icc a b) a ω g c u₀ v₀ u v)
    (hw : IsModal (Icc a b) a ω g c u₀ v₀ w z) (hc : ContinuousOn c (Icc a b)) :
    ∀ t ∈ Icc a b, u t = w t ∧ v t = z t := by
  obtain ⟨M, hM⟩ := Linear.uniform_bound hc
  have h := ODE_solution_unique_of_mem_Icc_right
    (v := fun t => Linear.field (ω ^ 2) (2 * g) (c t)) (s := fun _ => univ)
    (fun t ht => (Linear.lipschitz (hM t (Ico_subset_Icc_self ht)) _ _).lipschitzOnWith)
    (HasDerivWithinAt.continuousOn hu.field_deriv)
    (fun t ht => right_deriv (hu.field_deriv t (Ico_subset_Icc_self ht)) ht)
    (fun _ _ => trivial) (HasDerivWithinAt.continuousOn hw.field_deriv)
    (fun t ht => right_deriv (hw.field_deriv t (Ico_subset_Icc_self ht)) ht)
    (fun _ _ => trivial) (by simp [hu.initialU, hu.initialV, hw.initialU, hw.initialV])
  exact fun _ ht => Prod.mk.inj (h ht)

variable [CompleteSpace E]

theorem Linear.flow_modal (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (ω g : ℝ) (u₀ v₀ : E) :
    let f := flow hab hc (ω ^ 2, 2 * g, u₀, v₀)
    IsModal (Icc a b) a ω g c u₀ v₀ (fun t => (f t).1) (fun t => (f t).2) := by
  intro f
  refine ⟨by simp [f, flow_initial], by simp [f, flow_initial], ?_, ?_⟩
  · intro t ht
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (flow_deriv hab hc (ω ^ 2, 2 * g, u₀, v₀) t ht)
  · intro t ht
    rw [smul_smul, show -(ω * c t) * ω = -(ω ^ 2 * c t) by ring]
    exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      (flow_deriv hab hc (ω ^ 2, 2 * g, u₀, v₀) t ht)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- For measurable parameters and strongly measurable data the displacement
and the velocity are strongly measurable at each time, with one exceptional
set for the entire system of differential equations (in fact, none). -/
theorem spectral_linear_flow (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    {ω g : Y → ℝ} {u₀ v₀ : Y → E} (hω : Measurable ω) (hg : Measurable g)
    (hu : AEStronglyMeasurable u₀ ν) (hv : AEStronglyMeasurable v₀ ν) :
    ∃ u v : ℝ → Y → E,
      (∀ t ∈ Icc a b, AEStronglyMeasurable (u t) ν ∧ AEStronglyMeasurable (v t) ν) ∧
      (∀ y, IsModal (Icc a b) a (ω y) (g y) c (u₀ y) (v₀ y)
        (fun t => u t y) (fun t => v t y)) := by
  let p := fun y => (ω y ^ 2, 2 * g y, u₀ y, v₀ y)
  have hp : AEStronglyMeasurable p ν :=
    (hω.pow_const 2).aestronglyMeasurable.prodMk
      ((hg.const_mul 2).aestronglyMeasurable.prodMk (hu.prodMk hv))
  refine ⟨fun t y => (Linear.flow hab hc (p y) t).1, fun t y => (Linear.flow hab hc (p y) t).2,
    ?_, fun y => Linear.flow_modal hab hc (ω y) (g y) (u₀ y) (v₀ y)⟩
  intro t ht
  have hf := (Linear.continuous_flow_apply hab hc t ht).comp_aestronglyMeasurable hp
  exact ⟨hf.fst, hf.snd⟩

end Damping.Local
