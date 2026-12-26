module

public import Damping.SpectralScale

@[expose] public section

/-!
# Powers and terminal behaviour under frequency dilation

The energy variables are unchanged apart from the time argument. At
order q above the energy level both components are multiplied by
the same positive factor b^(-2q).
-/

noncomputable section
namespace Damping.Spectral

open Set MeasureTheory Filter Damping.SpectralTail
open scoped Topology

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    {P Q : ℝ → H} {b T : ℝ} {x z : H}

theorem Multiplies.dilate_input (h : Multiplies U (fun y => b * ω y) x z) :
    Multiplies U ω (b • x) z := by
  rw [Multiplies,map_smul]
  filter_upwards [h,Lp.coeFn_smul b (U x)] with y hy hc
  rw [hy,hc,Pi.smul_apply,mul_smul,smul_comm b]

theorem Multiplies.dilate_output (h : Multiplies U (fun y => b * ω y) x z) (hb : 0 < b) :
    Multiplies U ω x (b⁻¹ • z) := by
  rw [Multiplies,map_smul]
  filter_upwards [h,Lp.coeFn_smul b⁻¹ (U z)] with y hy hc
  rw [hc,Pi.smul_apply,hy,mul_smul,inv_smul_smul₀ hb.ne']

theorem Multiplies.dilate_power {q : ℝ}
    (h : Multiplies U (fun y => (b * ω y) ^ q) x z) (hb : 0 < b) (hw : ∀ y, 0 ≤ ω y) :
    Multiplies U (fun y => ω y ^ q) x ((b ^ q)⁻¹ • z) := by
  have he : (fun y => (b * ω y) ^ q) = fun y => b ^ q * ω y ^ q :=
    funext fun y => Real.mul_rpow hb.le (hw y)
  rw [he] at h
  exact h.dilate_output (Real.rpow_pos_of_pos hb q)

theorem SmoothPowers.dilate (h : SmoothPowers U (fun y => b * ω y) (Ico 0 T) P)
    (hb : 0 < b) (hw : ∀ y, 0 ≤ ω y) (k : ℝ) :
    SmoothPowers U ω (Ico 0 (b * T)) (fun t => k • P (t/b)) := by
  have hs := h.rescale hb k
  refine ⟨hs.1,?_⟩
  intro q hq
  obtain ⟨X,hX,hg⟩ := hs.2 q hq
  exact ⟨fun t => (b ^ (2*q))⁻¹ • X t,contDiffOn_const.smul hX,fun t ht =>
    (hg t ht).dilate_power hb hw⟩

end Damping.Spectral

namespace Damping.SpectralTail

open Damping.Spectral Set MeasureTheory Filter
open scoped Topology

variable {H Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    {P Q : ℝ → H} {b T : ℝ}

theorem OperatorBlowup.dilate (h : OperatorBlowup U (fun y => b * ω y) T P Q)
    (hb : 0 < b) (hw : ∀ y, 0 ≤ ω y) :
    OperatorBlowup U ω (b*T) (fun t => b • P (t/b)) (fun t => Q (t/b)) := by
  obtain ⟨hT,⟨X,hX,htrace⟩,hh⟩ := h
  refine ⟨mul_pos hb hT,⟨fun t => X (t/b),fun t ht =>
    (hX _ (scaled_time_mem hb ht)).dilate_input,?_⟩,?_⟩
  · rintro u v ⟨hp,hq⟩
    have ht : Tendsto (fun t => b * t) (𝓝[<] T) (𝓝[<] (b*T)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_const.mul continuous_id).continuousWithinAt.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_lt_mul_of_pos_left ht hb
    apply htrace u v
    simpa only [Function.comp_def,mul_div_cancel_left₀ _ hb.ne'] using
      And.intro (hp.comp ht) (hq.comp ht)
  intro q hq
  obtain ⟨A,B,hAB,hl⟩ := hh q hq
  let c := (b^(2*q))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hb _)
  refine ⟨fun t => c • A (t/b),fun t => c • B (t/b),?_,?_⟩
  · intro t ht
    have hv := hAB _ (scaled_time_mem hb ht)
    refine ⟨?_,hv.2.dilate_power hb hw⟩
    have hh' := scale_multiplier (hv.1.dilate_power hb hw) b
    have he : b * (b ^ (2 * (1/2 + q)))⁻¹ = c := by
      rw [show (2:ℝ)*(1/2+q) = 1+2*q by ring,Real.rpow_add hb,Real.rpow_one]
      unfold c
      field_simp
    rw [smul_smul,he] at hh'
    exact hh'
  simpa only [Function.comp_def,norm_smul,Real.norm_of_nonneg hc.le,mul_pow,mul_add] using
    (hl.comp (scaled_time_left hb T)).const_mul_atTop (sq_pos_of_pos hc)

end Damping.SpectralTail
