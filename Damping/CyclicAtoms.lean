module

public import Damping.CyclicMultiplier
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

/-!
# A frequency level and the kernel

A vector lies in a single eigenspace precisely when its entire intrinsic
measure is concentrated at that frequency. This includes the zero level
and allows a trivial kernel.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {A : H →ₗ.[𝕜] H}

/-- Point support of the scalar measure, including the zero vector. -/
theorem graph_level_iff_ae (hA : IsSelfAdjoint A) (h : Nonnegative A)
    {c : ℝ} (hc : 0 ≤ c) (x : H) :
    (x, ((c ^ 2 : ℝ) : 𝕜) • x) ∈ A.graph ↔
      ∀ᵐ t ∂intrinsicMeasure hA h x, t = c := by
  obtain ⟨_, _, _, U, ω, hU⟩ := exists_representation hA h
  have hm : Multiplies U (fun _ => c ^ 2) x (((c ^ 2 : ℝ) : 𝕜) • x) := by
    rw [Multiplies, map_smul]
    filter_upwards [Lp.coeFn_smul ((c ^ 2 : ℝ) : 𝕜) (U x)] with y hy
    exact hy.trans (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _).symm
  have he := hU.multiplies_iff_ae hA h (f := fun _ => c ^ 2) (g := fun t => t ^ 2)
    measurable_const (measurable_id.pow_const 2) hm
  rw [hU.2.2]
  refine he.trans ?_
  constructor
  · intro ht
    have hn : ∀ᵐ t ∂intrinsicMeasure hA h x, 0 ≤ t := by
      rw [ae_iff]
      simp only [not_le]
      exact intrinsicMeasure_nonneg_support hA h x
    filter_upwards [ht, hn] with t ht' ht₀
    exact (sq_eq_sq₀ ht₀ hc).mp ht'.symm
  · intro ht
    exact ht.mono fun _ ht' => congrArg (fun t : ℝ => t ^ 2) ht'.symm

theorem graph_level_iff_dirac (hA : IsSelfAdjoint A) (h : Nonnegative A)
    {c : ℝ} (hc : 0 ≤ c) (x : H) :
    (x, ((c ^ 2 : ℝ) : 𝕜) • x) ∈ A.graph ↔
      intrinsicMeasure hA h x = ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac c := by
  rw [graph_level_iff_ae hA h hc]
  constructor
  · intro ht
    have he : id =ᵐ[intrinsicMeasure hA h x] fun _ => c := ht
    have hm : (intrinsicMeasure hA h x).map id =
        (intrinsicMeasure hA h x).map (fun _ => c) := Measure.map_congr he
    rw [Measure.map_id, Measure.map_const, intrinsicMeasure_univ] at hm
    exact hm
  · intro he
    rw [he]
    exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_eq).mpr rfl) _

theorem graph_zero_iff_dirac (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    (x, 0) ∈ A.graph ↔
      intrinsicMeasure hA h x = ENNReal.ofReal (‖x‖ ^ 2) • Measure.dirac 0 := by
  simpa using graph_level_iff_dirac hA h (le_refl (0 : ℝ)) x

/-- A scalar atom for some vector occurs exactly at an eigenfrequency.
The equivalence does not assert that the entire measure is atomic. -/
theorem atom_iff_eigenfrequency (hA : IsSelfAdjoint A) (h : Nonnegative A)
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ x : H, intrinsicMeasure hA h x {c} ≠ 0) ↔
      ∃ z : H, z ≠ 0 ∧ (z, ((c ^ 2 : ℝ) : 𝕜) • z) ∈ A.graph := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, μ, _, U, ω, hU⟩ := exists_representation hA h
    have hS := hU.1 (measurableSet_singleton c)
    let hl := (Lp.memLp (U x)).indicator hS.nullMeasurableSet
    let z := U.symm (hl.toLp _)
    have hz : ⇑(U z) =ᵐ[DirectSum.measure μ] (ω ⁻¹' {c}).indicator (U x) := by
      unfold z
      rw [U.apply_symm_apply]
      exact hl.coeFn_toLp
    refine ⟨z, ?_, (graph_level_iff_ae hA h hc z).mpr ?_⟩
    · intro he
      rw [he, map_zero] at hz
      have hn : ∀ᵐ t ∂intrinsicMeasure hA h x, t ≠ c := by
        apply (hU.ae_intrinsicMeasure_iff hA h x (p := fun t => t ≠ c)
          (measurableSet_singleton c).compl).mpr
        filter_upwards [hz, Lp.coeFn_zero 𝕜 2 (DirectSum.measure μ)] with y hy hy' hne he'
        rw [hy', Pi.zero_apply, indicator_of_mem (show y ∈ ω ⁻¹' {c} from he')] at hy
        exact hne hy.symm
      rw [ae_iff] at hn
      apply hx
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using hn
    · apply (hU.ae_intrinsicMeasure_iff hA h z (p := fun t => t = c) measurableSet_eq).mpr
      filter_upwards [hz] with y hy hne
      by_contra he
      exact hne (hy.trans (indicator_of_notMem (show y ∉ ω ⁻¹' {c} from he) _))
  · rintro ⟨z, hne, hz⟩
    refine ⟨z, ?_⟩
    rw [(graph_level_iff_dirac hA h hc z).mp hz, smul_apply]
    have hp : 0 < ENNReal.ofReal (‖z‖ ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne))
    simpa using hp.ne'

end Damping.Spectral
