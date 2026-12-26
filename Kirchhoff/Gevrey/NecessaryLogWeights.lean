module

public import Kirchhoff.Gevrey.NecessaryLogDefs

@[expose] public section

/-!
# Spending part of a logarithmic radius

The estimate at order two supplies a preliminary power bound for the
endpoint term. The second comparison absorbs the two additional powers
of frequency in the upper tail after a strict decrease in radius.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter Kirchhoff.Gevrey.Scale
open scoped Topology

variable {X : Flow} {T p r : ℝ}

private theorem shifted_log_ge (n : ℕ) : 1 ≤ log (exp 1 + freq n) := by
  simpa only [Real.log_exp] using
    Real.log_le_log (exp_pos 1) (le_add_of_nonneg_right (freq_pos n).le)

private theorem shifted_log_power (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, log (exp 1 + freq n)^p ≤ b * freq n^a := by
  have hf : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => exp 1 + freq n) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (exp_pos 1).le) hf
  have hl := (isLittleO_log_rpow_rpow_atTop p ha).bound
    (show 0 < b / 2^a by positivity)
  filter_upwards [ht.eventually hl, hf.eventually (eventually_ge_atTop (exp 1))] with n hn he
  have hx := freq_pos n
  have hy : 0 < log (exp 1 + freq n) := zero_lt_one.trans_le (shifted_log_ge n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  apply hn.trans
  calc
    _ ≤ b / 2^a * (2 * freq n)^a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith only [he]) ha.le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hx.le, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

private theorem LogWeighted.compare (hw : X.LogWeighted p r) (w : ℕ → ℝ)
    (hw₀ : ∀ n, 0 ≤ w n)
    (hle : ∀ᶠ n : ℕ in atTop, w n ≤ exp (2*r*phi p (freq n))) :
    Summable (fun n => w n * X.e n 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hle
  unfold LogWeighted at hw
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (hw₀ _) (X.e_nonneg ..)) _
    ((summable_nat_add_iff N).mpr hw)
  intro n
  exact mul_le_mul_of_nonneg_right (hN (n+N) (Nat.le_add_left ..)) (X.e_nonneg ..)

/-- The shifted logarithmic weight dominates the order-two Gevrey
weight, with radius one, outside a finite set of frequencies. -/
theorem LogWeighted.gevrey (hw : X.LogWeighted p r) (hp : 1 ≤ p) (hr : 0 < r) :
    X.Weighted 2 1 := by
  refine hw.compare (fun n => exp (2*1*freq n^(1/2 : ℝ))) (fun n => (exp_pos _).le) ?_
  filter_upwards [shifted_log_power p (show (0:ℝ) < 1/2 by norm_num) hr] with n hn
  have hx := freq_pos n
  have hy := zero_lt_one.trans_le (Real.one_le_rpow (shifted_log_ge n) (zero_le_one.trans hp))
  apply Real.exp_le_exp.mpr
  rw [mul_one, mul_assoc 2 r]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [phi, ← mul_div_assoc, le_div_iff₀ hy]
  exact (mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos hx _).le).trans_eq (by
    rw [mul_left_comm, ← Real.rpow_add hx, show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one])

/-- Even after multiplication by squared frequency the series is
summable at every strictly smaller exponential coefficient. -/
theorem LogWeighted.absorb (hw : X.LogWeighted p r) (hp : 1 ≤ p) {d : ℝ} (hdr : d < 2*r) :
    Summable (fun n => freq n ^ 2 * exp (d * phi p (freq n)) * X.e n 0) := by
  refine hw.compare (fun n => freq n ^ 2 * exp (d * phi p (freq n))) (fun n => by positivity) ?_
  have ht := shifted_log_power (p+1) zero_lt_one (half_pos (sub_pos.mpr hdr))
  filter_upwards [ht] with n hn
  have hx := freq_pos n
  have hy := zero_lt_one.trans_le (Real.one_le_rpow (shifted_log_ge n) (zero_le_one.trans hp))
  have hz := zero_lt_one.trans_le (shifted_log_ge n)
  have hl := Real.log_le_log hx (le_add_of_nonneg_left (exp_pos 1).le)
  rw [Real.rpow_add_one hz.ne', Real.rpow_one] at hn
  have hlog : 2 * log (freq n) ≤ (2*r-d) * phi p (freq n) := by
    rw [phi, ← mul_div_assoc, le_div_iff₀ hy]
    linarith only [hn, mul_le_mul_of_nonneg_left hl hy.le]
  rw [← log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  linarith only [hlog]

#print axioms LogWeighted.gevrey
#print axioms LogWeighted.absorb

end Kirchhoff.Necessary.Flow
