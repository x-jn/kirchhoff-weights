module

public import Damping.DirectSum
public import Damping.DirectSumFinite
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

@[expose] public section

/-!
# Diagonal multipliers on arbitrary direct sums

An injective multiplier is nonzero almost everywhere, even when the
disjoint union has no countable exhaustion by sets of finite measure.
One finite component at a time suffices to test its kernel.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Damping.DirectSum

variable {ι X 𝕜 H : Type*} [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {μ : ι → Measure X}

theorem multiplication (V : H ≃ₗᵢ[𝕜] lp (fun i => Lp 𝕜 2 (μ i)) 2)
    (R : H →L[𝕜] H) (r : ι → X → ℝ)
    (hmul : ∀ x : H, ∀ i, ∀ᵐ t ∂μ i, V (R x) i t = r i t • V x i t) (x : H) :
    ∀ᵐ y ∂measure μ, (V.trans (equiv 𝕜 μ).symm) (R x) y =
      r y.1 y.2 • (V.trans (equiv 𝕜 μ).symm) x y := by
  apply ae_iff.mpr
  intro i
  filter_upwards [equiv_symm_apply_ae (V (R x)) i, equiv_symm_apply_ae (V x) i,
    hmul x i] with t h₁ h₂ h₃
  exact h₁.trans (h₃.trans (congrArg (r i t • ·) h₂.symm))

/-- Every non-null measurable set carries a unit vector. No countable
exhaustion is used, including on the whole space of the representation. -/
theorem exists_unit_supported [∀ i, IsFiniteMeasure (μ i)]
    (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (measure μ))
    {B : Set (Σ _ : ι, X)} (hB : MeasurableSet B) (hne : measure μ B ≠ 0) :
    ∃ x : H, ‖x‖ = 1 ∧ ∀ᵐ y ∂measure μ, y ∉ B → U x y = 0 := by
  obtain ⟨S, hSB, hS, hp, hf⟩ := exists_finite_subset hB hne
  let f := indicatorConstLp 2 hS hf.ne (1 : 𝕜)
  have hf₀ : f ≠ 0 := by
    have hn : 0 < ‖f‖ := by
      rw [show f = indicatorConstLp 2 hS hf.ne (1 : 𝕜) from rfl,
        norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
        measureReal_def]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf.ne) _
    exact norm_pos_iff.mp hn
  let c := (‖f‖⁻¹ : 𝕜)
  obtain ⟨x, hx⟩ := U.surjective (c • f)
  refine ⟨x, ?_, ?_⟩
  · rw [← U.norm_map, hx]
    exact norm_smul_inv_norm hf₀
  · rw [hx]
    have hs : ∀ᵐ y ∂measure μ, y ∉ S → f y = 0 := indicatorConstLp_coeFn_notMem
    filter_upwards [hs, Lp.coeFn_smul c f] with y hy hcy hn
    exact hcy.trans (by simp [hy (fun h => hn (hSB h))])

theorem ae_ne_zero [∀ i, IsFiniteMeasure (μ i)]
    (V : H ≃ₗᵢ[𝕜] lp (fun i => Lp 𝕜 2 (μ i)) 2)
    (R : H →L[𝕜] H) (r : ι → X → ℝ)
    (hmul : ∀ x : H, ∀ i, ∀ᵐ t ∂μ i, V (R x) i t = r i t • V x i t)
    (hinj : Function.Injective R) (hr : ∀ i, Measurable (r i)) :
    ∀ᵐ y ∂measure μ, r y.1 y.2 ≠ 0 := by
  let U := V.trans (equiv 𝕜 μ).symm
  let m : (Σ _ : ι, X) → ℝ := fun y => r y.1 y.2
  have hm : Measurable m := measurable_iff.mpr hr
  let B := {y | m y = 0}
  have hB : MeasurableSet B := hm (measurableSet_singleton (0 : ℝ))
  have hz : measure μ B = 0 := by
    by_contra hne
    obtain ⟨x, hn, hx⟩ := exists_unit_supported U hB hne
    have hUx : U (R x) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [multiplication V R r hmul x, hx] with y hy hyx
      change U (R x) y = m y • U x y at hy
      change U (R x) y = 0
      by_cases h : y ∈ B
      · rw [hy, show m y = 0 from h, zero_smul]
      · rw [hy, hyx h, smul_zero]
    have hx₀ : x = 0 := hinj (U.injective (by simpa using hUx))
    simp [hx₀] at hn
  rw [MeasureTheory.ae_iff]
  simpa [B, m] using hz

end Damping.DirectSum
