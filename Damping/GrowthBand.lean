module

public import Damping.GrowthDamping
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing a fixed bandwidth before the frequency factors

The old-mode loss uses the ratio `a ^ θ / a`. The fixed bandwidth works
for every frequency in the a priori range `[c * λ_l, C * λ_l]`.
-/

noncomputable section

namespace Damping.Waits

open Filter
open scoped Topology

variable {R a θ α C c C₁ C₂ ρ₀ : ℝ} {l j K : ℕ}

/-- Geometric ratio for scaled short waits. -/
def slowRatio (a θ : ℝ) := a ^ θ / a

theorem slowRatio_eq (ha : 1 < a) (θ : ℝ) :
    slowRatio a θ = a ^ (-(1 - θ)) := by
  rw [slowRatio, neg_sub, Real.rpow_sub (zero_lt_one.trans ha), Real.rpow_one]

theorem slowRatio_pow (ha : 1 < a) (θ : ℝ) (n : ℕ) :
    slowRatio a θ ^ n = a ^ (-(1 - θ) * (n : ℝ)) := by
  rw [slowRatio_eq ha, Real.rpow_mul_natCast (zero_le_one.trans ha.le)]

theorem slowRatio_pos (ha : 1 < a) (θ : ℝ) : 0 < slowRatio a θ := by
  rw [slowRatio_eq ha]
  exact Real.rpow_pos_of_pos (zero_lt_one.trans ha) _

theorem slowRatio_lt_one (ha : 1 < a) (hθ : θ < 1) : slowRatio a θ < 1 := by
  rw [slowRatio_eq ha]
  exact Real.rpow_lt_one_of_one_lt_of_neg ha (neg_neg_of_pos (sub_pos.mpr hθ))

/-- Select K after the chain and before fixing the frequency factors.
The four inequalities imply (K1), the far-past estimate, the replacement
for (K2), and the small-frequency-ratio condition for old modes. -/
theorem bandwidth_eventually (ha : 1 < a) (hθ : θ < 1) (hα : 0 < α)
    (hc : 0 < c) (hρ : 0 < ρ₀) (C C₁ C₂ : ℝ) :
    ∀ᶠ K : ℕ in atTop,
      2 * C < c * a ^ K ∧ C₁ * a⁻¹ ^ K ≤ α / 64 ∧
      C₂ * slowRatio a θ ^ (K + 1) / (1 - slowRatio a θ) ≤ α / 32 ∧
      C * a⁻¹ ^ K ≤ ρ₀ := by
  have ha0 := zero_lt_one.trans ha
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr ha0).le
    (inv_lt_one_of_one_lt₀ ha)
  have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one (slowRatio_pos ha θ).le
    (slowRatio_lt_one ha hθ)
  have hfar : Tendsto (fun K : ℕ => C₁ * a⁻¹ ^ K) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C₁
  have hnear : Tendsto (fun K : ℕ =>
      C₂ * slowRatio a θ ^ (K + 1) / (1 - slowRatio a θ)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul, mul_zero, zero_div] using
      ((ht'.mul_const (slowRatio a θ)).const_mul C₂).div_const (1 - slowRatio a θ)
  have hrat : Tendsto (fun K : ℕ => C * a⁻¹ ^ K) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C
  have hsep : Tendsto (fun K : ℕ => (2 * C) * a⁻¹ ^ K) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (2 * C)
  filter_upwards [hsep.eventually (gt_mem_nhds hc),
    hfar.eventually (ge_mem_nhds (div_pos hα (by norm_num : (0 : ℝ) < 64))),
    hnear.eventually (ge_mem_nhds (div_pos hα (by norm_num : (0 : ℝ) < 32))),
    hrat.eventually (ge_mem_nhds hρ)] with K hsep' hfar' hnear' hrat'
  rw [inv_pow, ← div_eq_mul_inv] at hsep'
  exact ⟨(div_lt_iff₀ (pow_pos ha0 K)).mp hsep', hfar', hnear', hrat'⟩

theorem choose_bandwidth (ha : 1 < a) (hθ : θ < 1) (hα : 0 < α)
    (hc : 0 < c) (hρ : 0 < ρ₀) (C C₁ C₂ : ℝ) (K₀ : ℕ) :
    ∃ K : ℕ, max 2 K₀ ≤ K ∧ 2 * C < c * a ^ K ∧ C₁ * a⁻¹ ^ K ≤ α / 64 ∧
      C₂ * slowRatio a θ ^ (K + 1) / (1 - slowRatio a θ) ≤ α / 32 ∧
      C * a⁻¹ ^ K ≤ ρ₀ :=
  ((eventually_ge_atTop (max 2 K₀)).and (bandwidth_eventually ha hθ hα hc hρ C C₁ C₂)).exists

/-- If the label generation is sufficiently later, its frequency is more
than twice the earlier one. -/
theorem band_separated (hR : 0 < R) (ha : 1 < a) (hc : 0 < c)
    (hK : 2 * C < c * a ^ K) (hl : j + K < l) {ω ω' : ℝ}
    (hω : ω ≤ C * freq R a j) (hω' : c * freq R a l ≤ ω') :
    2 * ω < ω' := by
  have hf := freq_pos hR (zero_lt_one.trans ha) j
  have hg := freq_mono hR.le ha.le hl.le
  rw [freq_add] at hg
  calc
    2 * ω ≤ 2 * (C * freq R a j) := by gcongr
    _ = 2 * C * freq R a j := (mul_assoc _ _ _).symm
    _ < c * a ^ K * freq R a j := mul_lt_mul_of_pos_right hK hf
    _ = c * (freq R a j * a ^ K) := by ring
    _ ≤ c * freq R a l := mul_le_mul_of_nonneg_left hg hc.le
    _ ≤ ω' := hω'

/-- The ρ bound on an edge well after the label generation. -/
theorem old_ratio_small (hR : 0 < R) (ha : 1 < a) (hρ : 0 < ρ₀)
    (hK : C * a⁻¹ ^ K ≤ ρ₀) (hj : l + K < j) {ω : ℝ}
    (hω : ω ≤ C * freq R a l) : ω / freq R a j ≤ ρ₀ := by
  have ha0 := zero_lt_one.trans ha
  have hf := freq_pos hR ha0
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos ha0 K)] at hK
  rw [div_le_iff₀ (hf j)]
  calc
    ω ≤ C * freq R a l := hω
    _ ≤ ρ₀ * a ^ K * freq R a l := mul_le_mul_of_nonneg_right hK (hf _).le
    _ = ρ₀ * freq R a (l + K) := by rw [freq_add]; ring
    _ ≤ ρ₀ * freq R a j :=
      mul_le_mul_of_nonneg_left (freq_mono hR.le ha.le hj.le) hρ.le

end Damping.Waits
