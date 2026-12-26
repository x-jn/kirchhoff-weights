module

public import Weights.FactorsScale
public import Weights.OldCost

@[expose] public section

/-!
# Joint width for the comparison of frequencies and the two far regimes

All constants and the positive rate are fixed before K. The resulting
width works for every spectrum inside the same two-sided envelope.
For Chosen.displaced, take L = f * lo and U = 2 * (g * hi).
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.Factors Filter Topology
open StageWeight (frequency)

variable {a L α ρ : ℝ}

theorem eventually_band_width (ha : 1 < a) (hL : 0 < L) (hα : 0 < α) (hρ : 0 < ρ)
    (U C₁ C₂ M r : ℝ) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧ C₁ / a^K ≤ α/64 ∧
      C₂ * Old.decayRatio a ^ (K+1) ≤ (1-Old.decayRatio a) * α/32 ∧
      Old.Wide M a U α r K ∧
      ∀ R : ℝ, 0 < R → ∀ w : Label → ℝ,
        (∀ i, L/2 * frequency a R i.1 ≤ w i ∧ w i ≤ U * frequency a R i.1) →
        (∀ i j : Label, i.1+K < j.1 → 2 * w i < w j) ∧
        (∀ (i : Label) (j : ℕ), i.1+K < j → w i / frequency a R j ≤ ρ) := by
  have h₀ := zero_lt_one.trans ha
  have ht : Tendsto (fun K : ℕ => K+1) atTop atTop := tendsto_add_atTop_nat 1
  have hg := tendsto_pow_atTop_atTop_of_one_lt ha
  have hh : Tendsto (fun K : ℕ => C₁ / a^K) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using (hg.inv_tendsto_atTop.const_mul C₁)
  obtain ⟨hd,hd'⟩ := Old.decayRatio_range ha
  have he : Tendsto (fun K : ℕ => C₂ * Old.decayRatio a ^ (K+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').comp ht).const_mul C₂
  have hsmall : 0 < (1-Old.decayRatio a) * α/32 :=
    div_pos (mul_pos (sub_pos.mpr hd') hα) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hh.eventually (ge_mem_nhds (show 0 < α/64 by positivity)),
    he.eventually (ge_mem_nhds hsmall), Old.eventually_wide ha hα M U r,
    eventually_width ha hL (U/2), (hg.comp ht).eventually (eventually_ge_atTop (U/ρ))]
    with K hk h₁ h₂ ho hw hu
  refine ⟨hk,h₁,h₂,ho,?_⟩
  intro R hR w h
  refine ⟨hw R hR w (by rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]; exact h),?_⟩
  intro i j hj
  have hf (k : ℕ) : 0 < frequency a R k := mul_pos hR (pow_pos h₀ _)
  have hu' : U ≤ a^(K+1) * ρ := (div_le_iff₀ hρ).mp hu
  have hle : frequency a R (i.1+(K+1)) ≤ frequency a R j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (by omega)) hR.le
  apply (div_le_iff₀ (hf j)).mpr
  calc
    _ ≤ U * frequency a R i.1 := (h i).2
    _ ≤ a^(K+1) * ρ * frequency a R i.1 :=
      mul_le_mul_of_nonneg_right hu' (hf i.1).le
    _ = ρ * frequency a R (i.1+(K+1)) := by rw [Old.freq_shift]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hρ.le

end Kirchhoff.Weights.Coupled
