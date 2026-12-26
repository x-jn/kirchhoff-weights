module

public import Kirchhoff.Gevrey.NecessaryLogDefs

@[expose] public section

/-!
# Splitting the spectrum at a logarithmic cutoff

The cutoff may be any positive real on the increasing tail of
the product of frequency with the weight. A single constant bounds
the high-frequency contribution for all admissible cutoffs and times.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set Filter Kirchhoff.Gevrey.Scale
open scoped Topology

variable {X : Flow} {T p r : ℝ}

/-- On the increasing tail, the gain in the logarithmic denominator
is at most the gain in the squared frequency. -/
private theorem tail_mono {N x : ℝ} (hp : 1 ≤ p) (hN : 0 < N)
    (hpN : p ≤ 2 * log (exp 1 + N)) (hx : N ≤ x) :
    N * phi p N ≤ x * phi p x := by
  have hx' := hN.trans_le hx
  have h₁ : 0 < log (exp 1 + N) :=
    log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hN))
  have h₂ := log_le_log (by positivity : 0 < exp 1 + N) (add_le_add_right hx (exp 1))
  have h₃ := h₁.trans_le h₂
  have hd : log (exp 1 + x) - log (exp 1 + N) ≤ log x - log N := by
    rw [← log_div (by positivity) (by positivity), ← log_div hx'.ne' hN.ne']
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hN]
    linarith only [mul_le_mul_of_nonneg_left hx (exp_pos 1).le]
  have hs := log_le_sub_one_of_pos (div_pos h₃ h₁)
  rw [log_div h₃.ne' h₁.ne'] at hs
  have hu : p * (log (log (exp 1 + x)) - log (log (exp 1 + N))) ≤
      2 * (log x - log N) := by
    calc
      _ ≤ p * (log (exp 1 + x) / log (exp 1 + N) - 1) :=
        mul_le_mul_of_nonneg_left hs (zero_le_one.trans hp)
      _ ≤ 2 * log (exp 1 + N) * (log (exp 1 + x) / log (exp 1 + N) - 1) :=
        mul_le_mul_of_nonneg_right hpN (sub_nonneg.mpr ((one_le_div h₁).mpr h₂))
      _ = 2 * (log (exp 1 + x) - log (exp 1 + N)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  unfold phi
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul hN.ne' (by positivity), log_mul hx'.ne' (by positivity),
    log_div hN.ne' (by positivity), log_div hx'.ne' (by positivity),
    log_rpow h₁, log_rpow h₃]
  linarith only [hu]

/-- A universal upper bound at the specified cutoff. No integer rounding
of this cutoff or knowledge of an inverse function is required. -/
theorem Valid.log_split (h : X.Valid T) (hp : 1 ≤ p)
    {d : ℝ} (hd : 0 < d)
    (hw : Summable (fun n => freq n ^ 2 * exp (d * phi p (freq n)) * X.e n 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q t N : ℝ), 0 < N → p ≤ 2 * log (exp 1 + N) →
      Q ≤ d * N * phi p N → t ∈ Ico 0 T →
      (∀ n, X.e n t ≤ X.C * X.e n 0 * exp (Q / freq n)) →
      X.M2 t ≤ X.E * N ^ 2 + A := by
  let W (n : ℕ) := freq n ^ 2 * exp (d * phi p (freq n)) * X.e n 0
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (by positivity) (X.e_nonneg ..)
  have hC : 0 < X.C := zero_lt_one.trans_le h.C_ge
  refine ⟨X.C * ∑' n, W n, mul_nonneg hC.le (tsum_nonneg hw₀), ?_⟩
  intro Q t N hN hpN hQ ht hm
  have hu := ((h.energy t ht).mul_right (N^2)).add (hw.hasSum.mul_left X.C)
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) (sq_nonneg N)) _)
  rw [← hu.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ X.e n t * N^2 + X.C * W n
  have hx := freq_pos n
  rcases le_total (freq n) N with hl|hl
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hC.le (hw₀ n)))
    rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hl 2) (X.e_nonneg ..)
  · have he : Q / freq n ≤ d * phi p (freq n) := by
      rw [div_le_iff₀ hx]
      apply hQ.trans
      rw [mul_assoc, mul_assoc, mul_comm (phi p (freq n))]
      exact mul_le_mul_of_nonneg_left (tail_mono hp hN hpN hl) hd.le
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (X.e_nonneg n t) (sq_nonneg N)))
    calc
      _ ≤ freq n ^ 2 * (X.C * X.e n 0 * exp (d * phi p (freq n))) := by
          apply mul_le_mul_of_nonneg_left ((hm n).trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
            (mul_nonneg hC.le (X.e_nonneg ..))
      _ = X.C * W n := by unfold W; ring

#print axioms Valid.log_split

end Kirchhoff.Necessary.Flow
