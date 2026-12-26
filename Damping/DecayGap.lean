module

public import Damping.DirectSumBands
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Weights.DomainSpectrum

@[expose] public section

/-!
# Recovering the modal gap from the operator spectrum

A band of positive measure in a disjoint union of finite spaces
carries a unit vector. At every point of the support of the squared
frequency this gives unit approximate eigenvectors of the original
operator. A bounded inverse of the shift precludes such vectors.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {A : H →ₗ.[𝕜] H}

/-- Only the left inverse of the real shifts below one is needed for
a nonnegative operator. -/
def ResolventBelowOne (A : H →ₗ.[𝕜] H) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ R : H →L[𝕜] H,
    ∀ x z : H, (x,z) ∈ A.graph → R (z - (r : 𝕜) • x) = x

theorem resolventBelowOne_of_spectrum {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {B : F →ₗ.[ℝ] F}
    (hB : Kirchhoff.Weights.operatorSpectrum B ⊆ Ici 1) : ResolventBelowOne B := by
  intro r _ hr
  have hn : r ∉ Kirchhoff.Weights.operatorSpectrum B :=
    fun h => hr.not_ge (hB h)
  change ¬ ¬ ∃ R, Kirchhoff.Weights.IsRealResolvent B r R at hn
  obtain ⟨R,hR⟩ := not_not.mp hn
  refine ⟨R, fun x z hxz => ?_⟩
  simpa using hR.left hxz

variable {ι X : Type*} [MeasurableSpace X] {μ : ι → Measure X}
    [∀ i, IsFiniteMeasure (μ i)] {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ)}
    {ω : (Σ _ : ι, X) → ℝ}

theorem Represents.approximate_of_support (hU : Represents A U ω)
    {r : ℝ} (hr : r ∈ ((DirectSum.measure μ).map (fun y => ω y ^ 2)).support)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x z : H, (x,z) ∈ A.graph ∧ ‖x‖ = 1 ∧ ‖z - (r : 𝕜) • x‖ ≤ ε := by
  let B := (fun y => ω y ^ 2) ⁻¹' (Icc (r-ε) (r+ε))
  have hB : MeasurableSet B := (hU.1.pow_const 2) measurableSet_Icc
  have hpos := Metric.nhds_basis_closedBall.mem_measureSupport.mp hr ε hε
  rw [Real.closedBall_eq_Icc, Measure.map_apply (hU.1.pow_const 2) measurableSet_Icc] at hpos
  obtain ⟨x,hx,hf⟩ := DirectSum.exists_unit_supported U hB hpos.ne'
  have hmul : MemLp (fun y => (ω y)^2 • U x y) 2 (DirectSum.measure μ) := by
    apply (Lp.memLp (U x)).of_le_mul (c := |r|+ε)
      ((hU.1.pow_const 2).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    filter_upwards [hf] with y hy
    by_cases hy' : y ∈ B
    · change ω y ^ 2 ∈ Icc (r-ε) (r+ε) at hy'
      change ‖(ω y)^2 • U x y‖ ≤ (|r| + ε) * ‖U x y‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (hy'.2.trans (add_le_add_left (le_abs_self r) ε)) (norm_nonneg _)
    · simp [hy hy']
  let z := U.symm (hmul.toLp _)
  have hz : ∀ᵐ y ∂DirectSum.measure μ, U z y = (ω y)^2 • U x y := by
    unfold z
    rw [U.apply_symm_apply]
    exact hmul.coeFn_toLp
  refine ⟨x,z,(hU.2.2 x z).mpr hz,hx,?_⟩
  have hle : ‖U z - (r : 𝕜) • U x‖ ≤ ε * ‖U x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hz,hf,Lp.coeFn_sub (U z) ((r : 𝕜) • U x),
      Lp.coeFn_smul (r : 𝕜) (U x)] with y hy hfy hs hr'
    rw [hs, Pi.sub_apply, hy, hr', Pi.smul_apply,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), ← sub_smul]
    by_cases hy' : y ∈ B
    · change ω y ^ 2 ∈ Icc (r-ε) (r+ε) at hy'
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr
        ⟨by linarith [hy'.1], by linarith [hy'.2]⟩) (norm_nonneg _)
    · simp [hfy hy']
  rwa [← map_smul, ← map_sub, U.norm_map, U.norm_map, hx, mul_one] at hle

theorem Represents.gap (hU : Represents A U ω) (hgap : ResolventBelowOne A) :
    ∀ᵐ y ∂DirectSum.measure μ, 1 ≤ ω y := by
  let κ := fun y => ω y ^ 2
  have hκ : Measurable κ := hU.1.pow_const 2
  have hs : ∀ᵐ y ∂DirectSum.measure μ, κ y ∈ ((DirectSum.measure μ).map κ).support :=
    ae_of_ae_map hκ.aemeasurable Measure.support_mem_ae
  filter_upwards [hs] with y hy
  by_contra! hlt
  have hlow : κ y < 1 := by
    unfold κ
    nlinarith [hU.2.1 y]
  obtain ⟨R,hR⟩ := hgap (κ y) (sq_nonneg _) hlow
  have hε : 0 < (‖R‖ + 1)⁻¹ := by positivity
  obtain ⟨x,z,hg,hx,hz⟩ := hU.approximate_of_support hy hε
  have hb := R.le_opNorm (z - (κ y : 𝕜) • x)
  rw [hR x z hg,hx] at hb
  have hsmall : ‖R‖ * (‖R‖ + 1)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (by positivity : 0 < ‖R‖ + 1)]
    linarith
  exact hsmall.not_ge (hb.trans <| mul_le_mul_of_nonneg_left hz (norm_nonneg _))

end Damping.Spectral
