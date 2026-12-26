module

public import Damping.DirectSumBands
public import Damping.DirectSumRoot
public import Damping.SpectralSupport
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

@[expose] public section

/-!
# Projection support and the real spectrum

In an arbitrary multiplication representation, spectral points are
characterized by nonzero projections on all windows. For the disjoint
union of finite cyclic measures this is equivalent to ordinary support
of the pushforward measure, without any separability hypothesis.
-/
noncomputable section
open Set MeasureTheory Kirchhoff.Weights
open Damping.Clusters
namespace Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {A : H →ₗ.[ℝ] H}

/-- A nonzero interval projection yields a unit quasimode of the square
root on its actual graph. The window need not contain an eigenvalue. -/
theorem Represents.root_quasimode (h : Represents A U ω) {c r : ℝ}
    (hp : projection U ω h.1 (Icc (c-r) (c+r)) ≠ 0) :
    ∃ x z : H, (x,z) ∈ (root U ω).graph ∧ ‖x‖ = 1 ∧ ‖z - c • x‖ ≤ r := by
  obtain ⟨x,hx,hfix⟩ := exists_projected_unit _ hp
    (projection_idem U ω h.1 _ measurableSet_Icc)
  have hs := fixed_ae_zero U ω h.1 measurableSet_Icc hfix
  have hm : MemLp (fun y => ω y * U x y) 2 ν := by
    apply (Lp.memLp (U x)).of_le_mul (c := |c|+r)
      (h.1.aestronglyMeasurable.mul (Lp.memLp (U x)).aestronglyMeasurable)
    filter_upwards [hs] with y hy
    rw [Pi.mul_apply]
    by_cases hb : ω y ∈ Icc (c-r) (c+r)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h.2.1 y)]
      exact mul_le_mul_of_nonneg_right (hb.2.trans
        (add_le_add_left (le_abs_self c) r)) (norm_nonneg _)
    · simp [hy hb]
  let z := U.symm (hm.toLp _)
  have hz : Multiplies U ω x z := by
    unfold Multiplies z
    rw [U.apply_symm_apply]
    exact hm.coeFn_toLp
  refine ⟨x, z, (root_graph_iff U ω _ _).mpr hz, hx, ?_⟩
  have he : ‖U z - c • U x‖ ≤ r * ‖U x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hz, hs, Lp.coeFn_sub (U z) (c • U x), Lp.coeFn_smul c (U x)]
      with y hy hy' hsub hsmul
    rw [hsub, Pi.sub_apply, hy, hsmul, Pi.smul_apply, ← sub_smul]
    by_cases hb : ω y ∈ Icc (c-r) (c+r)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩) (norm_nonneg _)
    · simp [hy' hb]
  rwa [← map_smul, ← map_sub, U.norm_map, U.norm_map, hx, mul_one] at he

variable [CompleteSpace H]

/-- A nonnegative real representation on any measure space has exactly
the operator-theoretic support prescribed by its spectral projections. -/
theorem Represents.frequency_iff_projection (h : Represents A U ω) {c : ℝ} :
    c ∈ frequencySpectrum A ↔
      ∀ r > 0, projection U ω h.1 (Icc (c-r) (c+r)) ≠ 0 := by
  refine ⟨h.projection_ne_zero h.operator_selfAdjoint c, ?_⟩
  intro hp
  rw [← h.sqrt_spectrum.2.2.2, mem_operatorSpectrum_iff h.sqrt_spectrum.1]
  intro ε hε
  obtain ⟨x,z,hg,hx,he⟩ := h.root_quasimode (hp _ (half_pos hε))
  exact ⟨x,z,hg, by rw [hx, mul_one]; exact he.trans_lt (half_lt_self hε)⟩

end Damping.Spectral

namespace Damping.DirectSum

variable {ι X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ι → Measure X} [∀ i, IsFiniteMeasure (μ i)]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (measure μ)} {ω : (Σ _ : ι, X) → ℝ} {A : H →ₗ.[ℝ] H}

/-- The projection criterion and the positive-measure criterion agree
on all Borel sets for the disjoint union of finite cyclic measures. -/
theorem projection_iff_measure (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 (measure μ)) (hm : Measurable ω)
    {B : Set ℝ} (hB : MeasurableSet B) :
    projection U ω hm B ≠ 0 ↔ 0 < measure μ (ω ⁻¹' B) := by
  rw [pos_iff_ne_zero, measure_ne_zero_iff_unit_supported U (hm hB)]
  constructor
  · intro hp
    obtain ⟨x,hx,hfix⟩ := exists_projected_unit _ hp (projection_idem U ω hm B hB)
    exact ⟨x, hx, fixed_ae_zero U ω hm hB hfix⟩
  · rintro ⟨x,hx,hs⟩ hp
    have hf : projection U ω hm B x = x := by
      apply U.injective
      apply Lp.ext
      filter_upwards [projection_ae U ω hm hB x, hs] with y hy hy'
      rw [hy]
      by_cases hb : y ∈ ω ⁻¹' B
      · exact indicator_of_mem hb _
      · rw [indicator_of_notMem hb, hy' hb]
    rw [hp] at hf
    change (0 : H) = x at hf
    simp [← hf] at hx

/-- The pushed-forward measure may have infinite mass. Nevertheless
its support is precisely the real spectrum of the nonnegative root. -/
theorem frequency_eq_support [CompleteSpace H] (h : Spectral.Represents A U ω) :
    frequencySpectrum A = ((measure μ).map ω).support := by
  ext c
  rw [h.frequency_iff_projection, Metric.nhds_basis_closedBall.mem_measureSupport]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [Real.closedBall_eq_Icc, Measure.map_apply h.1 measurableSet_Icc]
  exact projection_iff_measure U h.1 measurableSet_Icc

/-- The modal frequency lies in the operator spectrum of the square
root almost everywhere, even for an uncountable family of summands. -/
theorem ae_mem_frequencySpectrum [CompleteSpace H] (h : Spectral.Represents A U ω) :
    ∀ᵐ y ∂measure μ, ω y ∈ frequencySpectrum A := by
  rw [frequency_eq_support h]
  exact ae_of_ae_map h.1.aemeasurable
    (p := fun t => t ∈ ((measure μ).map ω).support) Measure.support_mem_ae

end Damping.DirectSum
