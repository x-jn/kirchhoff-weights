module

public import Weights.OldProduct
public import Weights.StageWeightLocal

@[expose] public section

/-!
# Tail cost and the far-future corollary

The cutoff K is fixed after all local constants, and before the physical
scale R. Only the short sequence S enters the exponential rate. Neither
the count nor the ratio of consecutive long half stays appears.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.PassiveTransfer Cascade.Products Gevrey.Averaging
open Finset Real Filter
open StageWeight (Waits frequency short eps)
open scoped Topology

variable {M a R α ω U r : ℝ} {H : ℕ → ℝ} {l K j n : ℕ}

def decayRatio (a : ℝ) := (√a)⁻¹

def tailRatio (a : ℝ) (K : ℕ) := decayRatio a ^ (K+1) * (1-decayRatio a)⁻¹

theorem decayRatio_range (ha : 1 < a) : 0 < decayRatio a ∧ decayRatio a < 1 := by
  have hh : 1 < √a := by
    simpa using Real.sqrt_lt_sqrt zero_le_one ha
  exact ⟨inv_pos.mpr (zero_lt_one.trans hh), inv_lt_one_of_one_lt₀ hh⟩

theorem freq_shift (a R : ℝ) (l k : ℕ) : frequency a R (l+k) = frequency a R l * a^k := by
  rw [frequency, frequency, pow_add, mul_assoc]

theorem short_shift (hw : Waits a R H) (l k : ℕ) :
    short a R (l+k) = short a R l * (√a)^k := by
  have hx := (hw.frequency_pos l).le
  have ha := hw.a_pos.le
  have hpow : √(a^k) = (√a)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ (√a), Real.sqrt_mul (pow_nonneg ha k), ih]
  rw [short, freq_shift, short, Real.sqrt_mul hx, hpow]

theorem short_square (hw : Waits a R H) (l : ℕ) :
    short a R l ^ 2 = frequency a R l :=
  Real.sq_sqrt (hw.frequency_pos _).le

theorem short_positive (hw : Waits a R H) (j : ℕ) : 0 < short a R j :=
  zero_lt_one.trans_le (hw.one_le_short j)

/-- Exact geometric profile for the contribution of a nominal old
frequency to the short part of a later generation. -/
theorem short_profile (hw : Waits a R H) (l k : ℕ) :
    frequency a R l * (short a R (l+k) / frequency a R (l+k)) =
      short a R l * decayRatio a ^ k := by
  have h := short_positive hw l
  have ha := Real.sqrt_pos.mpr hw.a_pos
  rw [← short_square hw l, ← short_square hw (l+k), short_shift hw,
    decayRatio, inv_pow]
  field_simp

theorem short_profile_sum (hw : Waits a R H) (l K : ℕ) :
    HasSum (fun i : ℕ => frequency a R l *
      (short a R (l+K+1+i) / frequency a R (l+K+1+i))) (short a R l * tailRatio a K) := by
  obtain ⟨hp,ha⟩ := decayRatio_range hw.growth
  have h := (hasSum_geometric_of_lt_one hp.le ha).mul_left
    (short a R l * decayRatio a ^ (K+1))
  rw [tailRatio, ← mul_assoc]
  convert h using 1
  funext i
  rw [show l+K+1+i = l+(K+1+i) by omega, short_profile hw, pow_add, mul_assoc]

theorem short_profile_exact (hw : Waits a R H) (l K : ℕ) :
    (∑' i : ℕ, frequency a R l *
      (short a R (l+K+1+i) / frequency a R (l+K+1+i))) = short a R l * tailRatio a K :=
  (short_profile_sum hw _ _).tsum_eq

def relative (a R ω : ℝ) (j : ℕ) (i : ℕ) := ω / frequency a R (j+i)

theorem short_bound (hw : Waits a R H) (hω : ω ≤ U*frequency a R l) (hu : 0 ≤ U)
    (hj : l+K+1 ≤ j) (i : ℕ) :
    relative a R ω j i * short a R (j+i) ≤ U * (frequency a R l *
      (short a R (l+K+1+i) / frequency a R (l+K+1+i))) := by
  have hx := short_positive hw (j+i)
  have hy := short_positive hw (l+K+1+i)
  have hℓ := hw.frequency_pos l
  have hmono := hw.short_mono (Nat.add_le_add_right hj i)
  rw [relative, ← short_square hw (j+i), ← short_square hw (l+K+1+i)]
  calc
    _ = ω / short a R (j+i) := by field_simp
    _ ≤ U*frequency a R l / short a R (j+i) := div_le_div_of_nonneg_right hω hx.le
    _ ≤ U*frequency a R l / short a R (l+K+1+i) :=
      div_le_div_of_nonneg_left (by positivity) hy hmono
    _ = _ := by field_simp

theorem short_sum_bound (hw : Waits a R H) (hω : ω ≤ U*frequency a R l) (hu : 0 ≤ U)
    (hj : l+K+1 ≤ j) (n : ℕ) :
    ∑ i ∈ range n, relative a R ω j i * short a R (j+i)
      ≤ U * (short a R l * tailRatio a K) := by
  have h := (short_profile_sum hw l K).mul_left U
  refine (sum_le_sum (s := range n) (fun i _ => short_bound hw hω hu hj i)).trans ?_
  refine (h.summable.sum_le_tsum (range n) (fun i _ => ?_)).trans_eq h.tsum_eq
  exact mul_nonneg hu (mul_nonneg (hw.frequency_pos _).le
    (div_nonneg (short_positive hw _).le (hw.frequency_pos _).le))

/-- Numerical choices for (K2), made independently of the scale and
of all individual waiting times. -/
def Wide (M a U α r : ℝ) (K : ℕ) : Prop :=
  4*M^5*U ≤ a^(K+1) ∧ Generation.rate M r * U * tailRatio a K ≤ α/16

theorem eventually_wide (ha : 1 < a) (hα : 0 < α) (M U r : ℝ) :
    ∀ᶠ K : ℕ in atTop, Wide M a U α r K := by
  have ht : Tendsto (fun K : ℕ => K+1) atTop atTop := tendsto_add_atTop_nat 1
  have hg := (tendsto_pow_atTop_atTop_of_one_lt ha).comp ht
  obtain ⟨hp,hq⟩ := decayRatio_range ha
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq).comp ht
  have hc : Tendsto (fun K => Generation.rate M r * U * tailRatio a K)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, tailRatio, zero_mul, mul_zero] using
      (hd.mul_const (1 - decayRatio a)⁻¹).const_mul (Generation.rate M r * U)
  filter_upwards [hg.eventually (eventually_ge_atTop (4*M^5*U)),
    hc.eventually (ge_mem_nhds (show 0 < α/16 by positivity))] with K hk hk'
  exact ⟨hk,hk'⟩

theorem Wide.slow (hK : Wide M a U α r K) (hw : Waits a R H)
    (hM : 0 ≤ M) (hω₀ : 0 < ω) (hω : ω ≤ U*frequency a R l)
    (hj : l+K+1 ≤ j) (i : ℕ) : Period.Slow M (relative a R ω j i) := by
  have hℓ := hw.frequency_pos l
  have ht := hw.frequency_pos (j+i)
  refine ⟨div_pos hω₀ ht, ?_⟩
  rw [relative, ← mul_div_assoc]
  apply (div_le_iff₀ ht).mpr
  rw [one_mul]
  calc
    _ ≤ 4*M^5*(U*frequency a R l) := mul_le_mul_of_nonneg_left hω (by positivity)
    _ = frequency a R l * (4*M^5*U) := by ring
    _ ≤ frequency a R l * a^(K+1) := mul_le_mul_of_nonneg_left hK.1 hℓ.le
    _ = frequency a R (l+(K+1)) := (freq_shift ..).symm
    _ ≤ _ := hw.frequency_mono (by omega)

theorem eventually_prefactor (hα : 0 < α) (M : ℝ) :
    ∀ᶠ R : ℝ in atTop, prefactor M ≤ Real.exp (α/32 * √R) := by
  have ht := Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop (show 0 < α/32 by positivity))
  exact ht.eventually (eventually_ge_atTop (prefactor M))

/-- The complete old-mode conclusion. The factor exp(α S_l / 16)
equals ε_l^(-1/4) in the manuscript's notation. -/
theorem far_future {g : ℕ → Generation}
    (hw : Waits a R H) (hM : Real.exp 1 ≤ M) (hα : 0 < α)
    (hr : 0 ≤ r) (hr' : r < 1)
    (hU : 0 ≤ U) (hω₀ : 0 < ω) (hω : ω ≤ U*frequency a R l)
    (hK : Wide M a U α r K) (hj : l+K+1 ≤ j)
    (hR : prefactor M ≤ Real.exp (α/32 * √R))
    (hg : ∀ i ≤ n, (g i).Valid M r (short a R (j+i)))
    (he : totalError g n ≤ 1) :
    ‖generations g (relative a R ω j) n‖ ≤ Real.exp (α/16 * short a R l) := by
  have hm := (Real.exp_pos _).le.trans hM
  have hrate := Generation.rate_nonneg hm hr'
  have h := generations_bound hM hr hr' hg (fun i _ => hK.slow hw hm hω₀ hω hj i)
    (fun i _ => hw.one_le_short (j+i)) he
  have hb := mul_le_mul_of_nonneg_left (short_sum_bound hw hω hU hj (n+1)) hrate
  have hl := mul_le_mul_of_nonneg_right hK.2 (short_positive hw l).le
  have hp := mul_le_mul_of_nonneg_left (hw.short_ge l) (show 0 ≤ α/32 by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hb, hl, hp]

theorem far_future_eps {g : ℕ → Generation}
    (hw : Waits a R H) (hM : Real.exp 1 ≤ M) (hα : 0 < α)
    (hr : 0 ≤ r) (hr' : r < 1)
    (hU : 0 ≤ U) (hω₀ : 0 < ω) (hω : ω ≤ U*frequency a R l)
    (hK : Wide M a U α r K) (hj : l+K+1 ≤ j)
    (hR : prefactor M ≤ Real.exp (α/32 * √R))
    (hg : ∀ i ≤ n, (g i).Valid M r (short a R (j+i)))
    (he : totalError g n ≤ 1) :
    ‖generations g (relative a R ω j) n‖ ≤ eps a R α l ^ (-(1/4) : ℝ) := by
  refine (far_future hw hM hα hr hr' hU hω₀ hω hK hj hR hg he).trans_eq ?_
  rw [eps, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

end Kirchhoff.Weights.Old
