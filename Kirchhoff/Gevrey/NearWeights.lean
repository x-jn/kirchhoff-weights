module

public import Kirchhoff.Gevrey.FarSum
public import Kirchhoff.Gevrey.Statement
public import Kirchhoff.Analysis.GaussianMajorant

@[expose] public section

/-!
# All nonanalytic Gevrey weights for one logarithmic clock

The time scale, the sparse integer embedding and the passive estimates are
fixed before choosing an order or a radius. A finite set of active slots at
the initial time needs no estimate. No upper bound on the waits enters here.
-/

noncomputable section

namespace Kirchhoff.Gevrey.NearWeights

open Cascade Cascade.Frequencies Terminal.GaussianMajorant Real Filter
open FarSum (profile profileFactor profile_lower ceilClock)
open scoped Topology

variable {a : ℝ} {L : Shift} {J r U s : ℝ} {H : ℕ → ℝ} {e : Label ↪ ℕ}

/-- Lower bound on the waits, without a restriction on the upper envelope. -/
structure Lower (a : ℝ) (L : Shift) (J : ℝ) (H : ℕ → ℝ) : Prop where
  growth : 1 < a
  shift : 0 < L.x
  scale : 1 ≤ J
  waits : ∀ j : ℕ, J^2 * a^j * profile L j ≤ H j

theorem lower_ceil (ha : 1 < a) (hL : 0 < L.x) (hJ : 1 ≤ J) :
    Lower a L J (ceilClock a J (profile L)) :=
  ⟨ha, hL, hJ, fun _ => Nat.le_ceil _⟩

theorem lower_of_clock {D : ℝ} (ha : 1 < a) (hL : 0 < L.x)
    (hc : FarSum.Clock a J D (profile L) H) : Lower a L J H :=
  ⟨ha, hL, hc.scale, hc.lower⟩

namespace Lower

theorem base (h : Lower a L J H) (j : ℕ) : a^j * profile L j ≤ H j := by
  have ha := zero_lt_one.trans h.growth
  have hw := (FarSum.profile_weight h.growth h.shift).positive j
  apply le_trans _ (h.waits j)
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.scale)

/-- The ratio between the true exponential rate a and the Gevrey multiplier
a^(1/s) is greater than one. Applying the logarithmic estimate to that
ratio absorbs an arbitrary constant in the exponent. -/
theorem absorbs (h : Lower a L J H) (hs : 1 < s) (hr : 0 < r) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, B * (a^j)^(1/s : ℝ) ≤ r * H j := by
  have ha := zero_lt_one.trans h.growth
  let b := a / a^(1/s : ℝ)
  have hb : 1 < b := by
    apply (one_lt_div (by positivity : 0 < a^(1/s : ℝ))).mpr
    exact (Real.rpow_lt_rpow_of_exponent_lt h.growth (show 1/s < 1 by
      simpa only [one_div] using inv_lt_one_of_one_lt₀ hs)).trans_eq
      (Real.rpow_one a)
  have hb' : 1 < √b := by simpa using Real.sqrt_lt_sqrt zero_le_one hb
  have hF := zero_lt_one.trans_le (FarSum.profileFactor_ge hb h.shift)
  have ht := tendsto_pow_atTop_atTop_of_one_lt hb'
  filter_upwards [ht.eventually (eventually_ge_atTop (B * profileFactor b L / r))] with j hj
  rw [FarSum.sqrt_pow (zero_lt_one.trans hb).le] at hj
  have hB : B ≤ r * (b^j * profile L j) := by
    apply le_of_mul_le_mul_right _ hF
    apply ((div_le_iff₀ hr).mp hj).trans
    apply (mul_le_mul_of_nonneg_right (profile_lower hb h.shift j) hr.le).trans_eq
    ring
  have hprod : b^j * (a^j)^(1/s : ℝ) = a^j := by
    unfold b
    rw [div_pow, ← Real.rpow_natCast_mul ha.le, mul_comm (j : ℝ), Real.rpow_mul_natCast ha.le,
      div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ r * (b^j * profile L j) * (a^j)^(1/s : ℝ) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = r * (a^j * profile L j) := by
      rw [show r * (b^j * profile L j) * (a^j)^(1/s : ℝ) =
        r * ((b^j * (a^j)^(1/s : ℝ)) * profile L j) by ring, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.base j) hr.le

/-- A linear lower bound in the generation suffices for the unused part
of the exponential decay. -/
theorem summable_decay (h : Lower a L J H) (hr : 0 < r) :
    Summable (fun j : ℕ => exp (-r * H j)) := by
  have ha := zero_lt_one.trans h.growth
  have hx : 1 < √a := by simpa using Real.sqrt_lt_sqrt zero_le_one h.growth
  have hF := zero_lt_one.trans_le (FarSum.profileFactor_ge h.growth h.shift)
  let c := r * (√a - 1) / profileFactor a L
  have hc : 0 < c := div_pos (mul_pos hr (sub_pos.mpr hx)) hF
  have hs : Summable (fun j : ℕ => exp (-c * j)) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hc
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_) hs
  have hb := one_add_mul_sub_le_pow (show -1 ≤ √a by linarith) j
  rw [FarSum.sqrt_pow ha.le] at hb
  have hu := (profile_lower h.growth h.shift j).trans
    (mul_le_mul_of_nonneg_left (h.base j) hF.le)
  have hg : (j : ℝ) * (√a - 1) ≤ profileFactor a L * H j := by linarith only [hb, hu]
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
  unfold c
  rw [div_mul_eq_mul_div, div_le_iff₀ hF]
  nlinarith only [mul_le_mul_of_nonneg_left hg hr.le]

/-- The estimate on each generation allows all radii for the same sequence. -/
theorem weighted_generations (h : Lower a L J H) (hr : 0 < r) (hs : 1 < s)
    (hU : 0 < U) (C t : ℝ) :
    Summable (fun j : ℕ => exp (2 * t * (U * a^j)^(1/s : ℝ)) *
      (C * exp (-r * H j))^2) := by
  have ha := zero_lt_one.trans h.growth
  apply Summable.of_norm_bounded_eventually ((h.summable_decay hr).mul_left (C^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.absorbs hs hr (2 * t * U^(1/s : ℝ))] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ exp _ * _ ^ 2)]
  rw [mul_pow, mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp, Real.mul_rpow hU.le (by positivity), Nat.cast_ofNat]
  linarith only [hj]

/-- Reindexing to the two letters per generation requires only the upper
frequency estimate. The absolute value of the radius makes this valid for
all real t, in particular every positive radius. -/
theorem weighted_labels (h : Lower a L J H) (hr : 0 < r) (hs : 1 < s)
    (hU : 0 < U) (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) (C t : ℝ) :
    Summable (fun i : Label => exp (2 * t * freq (e i)^(1/s : ℝ)) *
      (C * exp (-r * H i.1))^2) := by
  have ha := zero_lt_one.trans h.growth
  have hs' := zero_lt_one.trans hs
  have hsum := summable_labels (h.weighted_generations hr hs hU C |t|) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hsum
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have hω : 0 ≤ freq (e i) := by unfold freq; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self t) (by norm_num))
    (Real.rpow_le_rpow hω (hf i) (by positivity)) (by positivity) (by positivity)

end Lower

/-- The spectral envelope on all positive integer frequencies, including
the zero values off the sparse image. -/
def envelope (e : Label ↪ ℕ) (H : ℕ → ℝ) (C r : ℝ) : ℕ → ℝ :=
  fill e (fun i => C * exp (-r * H i.1))

@[simp] theorem on_label (e : Label ↪ ℕ) (H : ℕ → ℝ) (C r : ℝ) (i : Label) :
    envelope e H C r (e i) = C * exp (-r * H i.1) := fill_apply _ _ _

theorem off_label (e : Label ↪ ℕ) (H : ℕ → ℝ) (C r : ℝ) {n : ℕ}
    (hn : n ∉ Set.range e) : envelope e H C r n = 0 := fill_off _ _ hn

namespace Lower

theorem weighted_envelope (h : Lower a L J H) (hr : 0 < r) (hs : 1 < s)
    (hU : 0 < U) (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) (C t : ℝ) :
    Summable (fun n => exp (2 * t * freq n^(1/s : ℝ)) * envelope e H C r n ^ 2) := by
  unfold envelope
  rw [fill_map e _ (fun n y => exp (2 * t * freq n^(1/s : ℝ)) * y ^ 2) (by simp),
    summable_fill_iff]
  exact h.weighted_labels hr hs hU hf C t

/-- At the initial section a finite packet of active labels need not
satisfy the passive bound. The modal variables are x = frequency times
the displacement coefficient and v = velocity coefficient. -/
theorem weighted_pair (h : Lower a L J H) (hr : 0 < r) (hU : 0 < U)
    (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) {C : ℝ} {x v : ℕ → ℝ}
    (hp : ∀ᶠ n in cofinite, |x n| ≤ envelope e H C r n ∧ |v n| ≤ envelope e H C r n) :
    ∀ s : ℝ, 1 < s → ∀ t : ℝ, Summable (fun n =>
      exp (2 * t * freq n^(1/s : ℝ)) * (x n ^ 2 + v n ^ 2)) := by
  intro s hs t
  apply Summable.of_norm_bounded_eventually
    ((h.weighted_envelope hr hs hU hf C t).mul_right 2)
  filter_upwards [hp] with n hn
  have hx := pow_le_pow_left₀ (abs_nonneg _) hn.1 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hn.2 2
  rw [sq_abs] at hx hv
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ exp _ * (_ ^ 2 + _ ^ 2)),
    mul_assoc (Real.exp _) _ 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx, hv]) (Real.exp_pos _).le

/-- A formulation with the label bounds and support written separately.
The number k of generations exempted from the bound is arbitrary. -/
theorem weighted_sparse (h : Lower a L J H) (hr : 0 < r) (hU : 0 < U)
    (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) {C : ℝ} {x v : ℕ → ℝ} {k : ℕ}
    (hzero : ∀ n, n ∉ Set.range e → x n = 0 ∧ v n = 0)
    (hp : ∀ i : Label, k ≤ i.1 →
      |x (e i)| ≤ C * exp (-r * H i.1) ∧ |v (e i)| ≤ C * exp (-r * H i.1)) :
    ∀ s : ℝ, 1 < s → ∀ t : ℝ, Summable (fun n =>
      exp (2 * t * freq n^(1/s : ℝ)) * (x n ^ 2 + v n ^ 2)) := by
  apply h.weighted_pair (C := C) hr hU hf
  let F : Finset Label := Finset.range k ×ˢ Finset.univ
  filter_upwards [(F.map e).eventually_cofinite_notMem] with n hn
  by_cases hne : n ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hne
    have hki : k ≤ i.1 := by
      by_contra! hlt
      exact hn (Finset.mem_map.mpr ⟨i, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩, rfl⟩)
    rw [on_label]
    exact hp i hki
  · obtain ⟨hx, hv⟩ := hzero n hne
    simp only [hx, hv, abs_zero, off_label e H C r hne, le_refl, and_self]

/-- Directly use a bound outside a finite packet in the full spectrum.
Both coefficients are those of the normalized sine functions. -/
theorem data (h : Lower a L J H) (hr : 0 < r) (hU : 0 < U)
    (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) {C : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hp : ∀ᶠ n in cofinite, |freq n * coeff u₀ n| ≤ envelope e H C r n ∧
      |coeff u₁ n| ≤ envelope e H C r n) :
    ∀ s : ℝ, 1 < s → ∀ t : ℝ, GevreyData s t u₀ u₁ := by
  simpa only [GevreyData, mul_pow] using
    h.weighted_pair (x := fun n => freq n * coeff u₀ n) (v := coeff u₁) hr hU hf hp

/-- The same two initial functions belong to all the indicated classes,
with no dependence of the data or the clock on the order. -/
theorem data_sparse (h : Lower a L J H) (hr : 0 < r) (hU : 0 < U)
    (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) {C : ℝ} {u₀ u₁ : ℝ → ℝ} {k : ℕ}
    (hzero : ∀ n, n ∉ Set.range e → coeff u₀ n = 0 ∧ coeff u₁ n = 0)
    (hp : ∀ i : Label, k ≤ i.1 →
      |freq (e i) * coeff u₀ (e i)| ≤ C * exp (-r * H i.1) ∧
      |coeff u₁ (e i)| ≤ C * exp (-r * H i.1)) :
    ∀ s : ℝ, 1 < s → ∀ t : ℝ, GevreyData s t u₀ u₁ := by
  have hz : ∀ n, n ∉ Set.range e → freq n * coeff u₀ n = 0 ∧ coeff u₁ n = 0 := by
    intro n hn
    obtain ⟨hx, hv⟩ := hzero n hn
    exact ⟨by rw [hx, mul_zero], hv⟩
  simpa only [GevreyData, mul_pow] using
    h.weighted_sparse (x := fun n => freq n * coeff u₀ n) (v := coeff u₁) hr hU hf hz hp

end Lower

/-- The integer ceiling of the prescribed logarithmic clock works for every
radius at every order strictly greater than one. -/
theorem weighted_ceil (ha : 1 < a) (hL : 0 < L.x) (hJ : 1 ≤ J) (hr : 0 < r)
    (hU : 0 < U) (hf : ∀ i : Label, freq (e i) ≤ U * a^i.1) (C : ℝ) :
    ∀ s : ℝ, 1 < s → ∀ t : ℝ, Summable (fun n =>
      exp (2 * t * freq n^(1/s : ℝ)) * envelope e (ceilClock a J (profile L)) C r n ^ 2) :=
  fun _ hs t => (lower_ceil ha hL hJ).weighted_envelope hr hs hU hf C t

end Kirchhoff.Gevrey.NearWeights

#print axioms Kirchhoff.Gevrey.NearWeights.Lower.absorbs
#print axioms Kirchhoff.Gevrey.NearWeights.Lower.weighted_envelope
#print axioms Kirchhoff.Gevrey.NearWeights.Lower.weighted_sparse
#print axioms Kirchhoff.Gevrey.NearWeights.Lower.data
#print axioms Kirchhoff.Gevrey.NearWeights.Lower.data_sparse
#print axioms Kirchhoff.Gevrey.NearWeights.weighted_ceil
