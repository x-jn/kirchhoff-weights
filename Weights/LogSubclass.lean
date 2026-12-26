module

public import Kirchhoff.Gevrey.ShiftCompareOrders
public import Weights.Statement
public import Weights.WaitExamples

@[expose] public section

/-!
# Comparison below a logarithmic example

A single radius at a strictly smaller order suffices. The finite initial
segment of the sequence of weights is unrestricted.
-/
noncomputable section
namespace Kirchhoff.Weights
open Real Filter Gevrey.Scale

def BelowLog (p : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, φ (freq n) ≤ C * phi p (freq n)

private theorem split_weight {x y a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hy : 0 ≤ y) (hx : x ≤ a) (hyb : y ≤ b) :
    x * y ≤ a^2 + b^2 := by
  have h := mul_le_mul hx hyb hy ha
  nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]

theorem allData_of_phiData {f g : ℝ → ℝ} {φ : ℝ → ℝ} {p s r : ℝ}
    (hs : s < p) (hr : 0 < r) (hd : PhiData s r f g)
    (hm : ∀ k : ℕ, InDomain k f ∧ InDomain k g) (hw : BelowLog p φ) :
    AllData φ f g := by
  obtain ⟨C,hC,h⟩ := hw
  intro Θ q hΘ hq
  obtain ⟨k,hk⟩ := exists_nat_ge q
  unfold PhiData at hd
  apply (hd.add ((hm k).1.2.add (hm k).2.2)).of_norm_bounded_eventually_nat
  filter_upwards [h, eventually_phi_le hs hr (Θ*C)] with n hn hn'
  have h₁ : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have h₀ : 0 < freq n := zero_lt_one.trans_le h₁
  have hx : exp (Θ * φ (freq n)) ≤ exp (r * phi s (freq n)) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hn hΘ.le).trans ((mul_assoc _ _ _).symm.le.trans hn')
  have hy : freq n ^ q ≤ freq n ^ (2 * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
  have hab := split_weight (exp_pos _).le (by positivity) (by positivity) hx hy
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right hab (by positivity)).trans ?_
  rw [add_mul, show (exp (r * phi s (freq n))) ^ 2 = exp (2*r*phi s (freq n)) by
    rw [sq, ← Real.exp_add]; congr 1; ring]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₁)) le_rfl) (exp_pos _).le
  · simp only [mode, mul_pow, mul_add]; exact le_rfl

theorem logPower_below {p : ℝ} (hp : 1 < p) : BelowLog p (Examples.logPower p) := by
  refine ⟨1,one_pos,?_⟩
  have ht : Tendsto freq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ freq n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (exp (max 0 (p - 2)))),
    ht.eventually (eventually_ge_atTop (exp 1))] with n hn he
  have h₀ : 0 < freq n := (exp_pos 1).trans_le he
  simp only [Examples.logPower, max_eq_right hn, one_mul, phi]
  have hl : 0 < log (exp 1 + freq n) :=
    log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ h₀))
  refine div_le_div_of_nonneg_left h₀.le (Real.rpow_pos_of_pos hl _) ?_
  apply Real.rpow_le_rpow hl.le _ (zero_lt_one.trans hp).le
  have h₂ : 2 ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    log (exp 1 + freq n) ≤ log (exp 2 * freq n) := by
      apply log_le_log (by positivity)
      exact (show exp 1 + freq n ≤ 2 * freq n by linarith).trans
        (mul_le_mul_of_nonneg_right h₂ h₀.le)
    _ = _ := by rw [log_mul (exp_pos _).ne' h₀.ne', log_exp]

end Kirchhoff.Weights
