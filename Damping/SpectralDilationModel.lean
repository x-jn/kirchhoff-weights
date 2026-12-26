module

public import Damping.SpectralDilationSubset

@[expose] public section

/-!
# Exact dilation of the graph and spectrum

Writing b for the reciprocal of the spatial dilation, the new
operator is b²A on the original domain. The resolvent calculation
below treats continuous spectrum and zero in the same way as all
other spectral points.
-/

noncomputable section
namespace Damping.Spectral.Dilation

open MeasureTheory Set Kirchhoff.Weights

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {A B : H →ₗ.[ℝ] H} {b w : ℝ}

def SmallCover (A : H →ₗ.[ℝ] H) : Prop :=
  ∃ L > (0:ℝ), ∀ t : ℝ, L ≤ t → ∃ u ∈ frequencySpectrum A, |u-t| ≤ 1/4

theorem graph_iff (hA : Represents A U ω) (hB : Represents B U (fun y => b * ω y))
    (hb : 0 < b) (x z : H) : (x,z) ∈ A.graph ↔ (x,b^2 • z) ∈ B.graph := by
  rw [hA.2.2,hB.2.2,map_smul]
  constructor
  · intro h
    filter_upwards [h,Lp.coeFn_smul (b^2) (U z)] with y hy hz
    rw [hz,Pi.smul_apply,mul_pow,mul_smul,hy]
  intro h
  filter_upwards [h,Lp.coeFn_smul (b^2) (U z)] with y hy hz
  rw [hz,Pi.smul_apply,mul_pow,mul_smul] at hy
  exact smul_right_injective ℝ (pow_ne_zero 2 hb.ne') hy

theorem frequency (hA : Represents A U ω) (hB : Represents B U (fun y => b * ω y))
    (hb : 0 < b) (hw : w ∈ frequencySpectrum A) : b*w ∈ frequencySpectrum B := by
  refine ⟨mul_nonneg hb.le hw.1,?_⟩
  rintro ⟨R,hR⟩
  refine hw.2 ⟨b^2 • R,?_,?_⟩
  · intro y
    rw [graph_iff hA hB hb]
    have h := hR.right (b^2 • y)
    rw [map_smul,mul_pow,mul_smul] at h
    rw [smul_add]
    exact h
  intro x z hx
  have h := hR.left ((graph_iff hA hB hb x z).mp hx)
  rw [mul_pow,mul_smul,← smul_sub,map_smul] at h
  exact h

theorem frequency_iff (hA : Represents A U ω) (hB : Represents B U (fun y => b * ω y))
    (hb : 0 < b) : b*w ∈ frequencySpectrum B ↔ w ∈ frequencySpectrum A := by
  refine ⟨fun hw => ?_,frequency hA hB hb⟩
  have hA' : Represents A U (fun y => b⁻¹ * (b * ω y)) := by
    simpa only [inv_mul_cancel_left₀ hb.ne'] using hA
  simpa only [inv_mul_cancel_left₀ hb.ne'] using frequency hB hA' (inv_pos.mpr hb) hw

theorem normalize [CompleteSpace H] (hA : Represents A U ω)
    (hrel : RelativelyDense (frequencySpectrum A)) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ B : H →ₗ.[ℝ] H,
      Represents B U (fun y => b * ω y) ∧ IsSelfAdjoint B ∧ Nonnegative B ∧ SmallCover B := by
  obtain ⟨b,hb,hb1,B,hB,hs,hn,L,hL,hc⟩ := normalize_subset hA _ hrel
  refine ⟨b,hb,hb1,B,hB,hs,hn,L,hL,?_⟩
  intro t ht
  obtain ⟨u,hu,h⟩ := hc t ht
  exact ⟨b*u,frequency hA hB hb hu,h⟩

end Damping.Spectral.Dilation
