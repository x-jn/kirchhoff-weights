module

public import Damping.DirectSumRoot
public import Damping.SpectralReal

@[expose] public section

/-!
# Dilation with a specified covering set

The selected points remember their membership in the original set.
This lets the same argument retain a family of eigenvectors or use
the full frequency spectrum.
-/

noncomputable section
namespace Damping.Spectral.Dilation

open MeasureTheory Set Kirchhoff.Weights

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {A B : H →ₗ.[ℝ] H} {b w : ℝ}

theorem normalize_subset [CompleteSpace H] (hA : Represents A U ω)
    (S : Set ℝ) (hrel : RelativelyDense S) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ B : H →ₗ.[ℝ] H,
      Represents B U (fun y => b * ω y) ∧ IsSelfAdjoint B ∧ Nonnegative B ∧
        ∃ L > (0:ℝ), ∀ t : ℝ, L ≤ t → ∃ u ∈ S, |b*u-t| ≤ 1/4 := by
  obtain ⟨C,hC,L,hL,hcover⟩ := hrel
  let b := (max 1 (4*C))⁻¹
  have hm : 1 ≤ max 1 (4*C) := le_max_left _ _
  have hm' := zero_lt_one.trans_le hm
  have hb : 0 < b := inv_pos.mpr hm'
  have hb' : b ≤ 1 := inv_le_one_of_one_le₀ hm
  have hbC : b*C ≤ 1/4 := by
    apply (inv_mul_le_iff₀ hm').mpr
    linarith only [le_max_right (1:ℝ) (4*C)]
  let B := root U (fun y => (b * ω y)^2)
  have hB : Represents B U (fun y => b * ω y) :=
    ⟨measurable_const.mul hA.1,fun y => mul_nonneg hb.le (hA.2.1 y),
      fun x z => root_graph_iff U _ x z⟩
  refine ⟨b,hb,hb',B,hB,hB.operator_selfAdjoint,
    nonnegative_iff.mpr hB.operator_nonnegative,b*L,mul_pos hb hL,?_⟩
  intro t ht
  obtain ⟨u,hu,hu'⟩ := hcover (t/b) ((le_div_iff₀' hb).mpr ht)
  refine ⟨u,hu,?_⟩
  have he : b*u - t = b * (u - t/b) := by rw [mul_sub,mul_div_cancel₀ _ hb.ne']
  rw [he,abs_mul,abs_of_pos hb]
  exact (mul_le_mul_of_nonneg_left hu' hb.le).trans hbC

end Damping.Spectral.Dilation
