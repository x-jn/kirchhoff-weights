module

public import Damping.GrowthConsequences
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Superpolynomial passive cutoffs

The only lower bound on the short waits used here is the square of the
logarithm. In particular there is no assumption of power growth in λ.
-/

noncomputable section

namespace Damping.Waits

open Filter
open scoped Topology

variable {a α q : ℝ} {𝒮 𝒰 : ℝ → ℕ → ℝ}

/-- The amplitude of a passive mode in generation `l`. -/
def cutoff (α : ℝ) (S : ℕ → ℝ) (l : ℕ) := Real.exp (-α * S l / 4)

/-- The reciprocal frequencies form a geometric series. -/
theorem inv_freq_hasSum (ha : 1 < a) (R : ℝ) :
    HasSum (fun j => (freq R a j)⁻¹) (R⁻¹ * (1 - a⁻¹)⁻¹) := by
  have ha0 := zero_lt_one.trans ha
  have hg := hasSum_geometric_of_lt_one (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha)
  simpa only [freq, mul_inv, inv_pow] using hg.mul_left R⁻¹

/-- For each positive decay coefficient and each fixed real power the
estimate is uniform over all generations once `R` is large enough. -/
theorem exp_le_freq_pow (ha : 1 < a)
    (hs : ∀ᶠ R : ℝ in atTop, ∀ j, Real.log (freq R a j) ^ 2 ≤ 𝒮 R j)
    {c : ℝ} (hc : 0 < c) (p : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ j, Real.exp (-c * 𝒮 R j) ≤ (freq R a j) ^ (-p) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (p / c)), hs]
    with R hR hbound hs'
  intro j
  have hf := one_le_freq hR ha.le j
  have hf0 := zero_lt_one.trans_le hf
  have hx := hbound.trans (le_freq (zero_le_one.trans hR) ha.le j)
  have hlog := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hlog
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hlog) (Real.log_nonneg hf)
  rw [Real.rpow_def_of_pos hf0, Real.exp_le_exp]
  linarith only [h, mul_le_mul_of_nonneg_left (hs' j) hc.le]

/-- Both assertions of [P] `eq:epssmall` with the new short waits.
The parameter `q` may be any positive real. -/
theorem cutoff_small (ha : 1 < a) (hα : 0 < α) (hq : 0 < q)
    (hs : ∀ᶠ R : ℝ in atTop, ∀ j, Real.log (freq R a j) ^ 2 ≤ 𝒮 R j)
    (hu : ∀ᶠ R : ℝ in atTop, ∀ j, 1 ≤ 𝒰 R j) :
    (∀ᶠ R : ℝ in atTop,
      Summable (fun j => (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q)) ∧
      ∀ j, Real.exp (-(α / q) * 𝒮 R j) ≤ (err (𝒰 R) R a j) ^ q) ∧
    Tendsto (fun R => ∑' j, (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q))
      atTop (𝓝 0) := by
  have hbound := exp_le_freq_pow ha hs (div_pos hα (mul_pos (by norm_num : (0 : ℝ) < 4) hq))
    (q + 1)
  have hb : ∀ᶠ R : ℝ in atTop,
      Summable (fun j => (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q)) ∧
      0 ≤ (∑' j, (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q)) ∧
      (∑' j, (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q)) ≤ R⁻¹ * (1 - a⁻¹)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with R hR hbound'
    have hf := freq_pos hR (zero_lt_one.trans ha)
    have h0 (j : ℕ) : 0 ≤ (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q) :=
      mul_nonneg (Real.rpow_nonneg (hf j).le _)
        (Real.rpow_nonneg (Real.exp_pos _).le _)
    have hle (j : ℕ) :
        (freq R a j) ^ q * cutoff α (𝒮 R) j ^ (1 / q) ≤ (freq R a j)⁻¹ := by
      have hc : cutoff α (𝒮 R) j ^ (1 / q) = Real.exp (-(α / (4 * q)) * 𝒮 R j) := by
        rw [cutoff, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        ring
      rw [hc]
      apply le_trans (mul_le_mul_of_nonneg_left (hbound' j) (Real.rpow_nonneg (hf j).le q))
      rw [← Real.rpow_add (hf j), show q + -(q + 1) = -1 by ring, Real.rpow_neg_one]
    have hgrid := inv_freq_hasSum ha R
    have hsum := Summable.of_nonneg_of_le h0 hle hgrid.summable
    exact ⟨hsum, tsum_nonneg h0, (hsum.tsum_le_tsum hle hgrid.summable).trans_eq hgrid.tsum_eq⟩
  constructor
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hb, hu,
      exp_le_freq_pow ha hs (div_pos hα hq) q] with R hR hb' hu' he
    refine ⟨hb'.1, ?_⟩
    intro j
    have hf := freq_pos hR (zero_lt_one.trans ha) j
    have hi := he j
    rw [Real.rpow_neg hf.le, ← Real.inv_rpow hf.le] at hi
    exact hi.trans (Real.rpow_le_rpow (inv_pos.mpr hf).le (clock_le_err hR ha hu' j) hq.le)
  · have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have ht : Tendsto (fun R : ℝ => R⁻¹ * (1 - a⁻¹)⁻¹) atTop (𝓝 0) := by
      simpa only [zero_mul] using hi.mul_const (1 - a⁻¹)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hb.mono fun _ h => h.2.1) (hb.mono fun _ h => h.2.2)

end Damping.Waits
