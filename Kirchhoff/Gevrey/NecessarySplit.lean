module

public import Kirchhoff.Gevrey.NecessaryDefs

@[expose] public section

/-!
# A uniform spectral splitting estimate

The high modes spend only part of the available exponential weight.
Below the cutoff we use the energy at the observation time. The cutoff
is real, so rounding introduces no loss in the leading constant.
-/

noncomputable section
namespace Kirchhoff.Necessary.Flow

open Real Set

variable {X : Flow} {T s r d Q x : ℝ}

/-- A fixed loss in the exponential weight absorbs two powers of frequency. -/
private theorem absorb (hs : 0 < s) (hdr : d < 2*r) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 < x →
      x ^ 2 * exp (d * x^(1/s:ℝ)) ≤ B * exp (2*r*x^(1/s:ℝ)) := by
  let b := (2*r-d)/(2*s)
  have hb : 0 < b := div_pos (sub_pos.mpr hdr) (by positivity)
  refine ⟨exp (-(2*s)*(log b + 1)), exp_pos _, fun x hx => ?_⟩
  have hy := rpow_pos_of_pos hx (1/s)
  have hl := log_le_sub_one_of_pos (mul_pos hb hy)
  rw [log_mul hb.ne' hy.ne', log_rpow hx] at hl
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*s)
  rw [mul_add, ← mul_assoc (2*s) (1/s), show 2*s*(1/s) = 2 by field_simp,
    mul_sub, ← mul_assoc (2*s) b, show 2*s*b = 2*r-d by unfold b; field_simp] at hm
  rw [← exp_add, ← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_exp]
  push_cast
  linarith only [hm]

/-- The low-frequency criterion implies the squared cutoff bound. -/
private theorem below (hs : 1 < s) (hd : 0 < d) (hx : 0 < x)
    (h : d * x^(1/s:ℝ) < Q/x) :
    x^2 ≤ (Q/d)^(1 + 1 / exponent s : ℝ) := by
  have h₁ : 0 < s - 1 := sub_pos.mpr hs
  have h₂ : 0 < s := zero_lt_one.trans hs
  have h₃ : exponent s = (s+1)/(s-1) := by
    unfold exponent power
    field_simp
    ring
  have h₄ : 0 < exponent s := h₃ ▸ div_pos (by positivity) h₁
  have hp : (1/s+1)*(1 + 1 / exponent s) = 2 := by
    rw [h₃]
    field_simp
    ring
  have hlo : x^(1/s + 1 : ℝ) ≤ Q/d := by
    rw [rpow_add_one hx.ne', le_div_iff₀ hd]
    linarith only [(lt_div_iff₀ hx).mp h]
  have hr := rpow_le_rpow (by positivity : 0 ≤ x^(1/s + 1 : ℝ)) hlo
    (by positivity : 0 ≤ 1 + 1 / exponent s)
  rwa [← rpow_mul hx.le, hp, rpow_two] at hr

/-- A modal bound of the form exp(Q/n) controls the squared higher energy.
The additive constant is independent of both Q and the time. -/
theorem Valid.split (h : X.Valid T) (hs : 1 < s) (_hr : 0 < r)
    (hw : X.Weighted s r) {d : ℝ} (hd : 0 < d) (hdr : d < 2*r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q t : ℝ), 0 ≤ Q → t ∈ Ico 0 T →
      (∀ n, X.e n t ≤ X.C * X.e n 0 * exp (Q / freq n)) →
      X.M2 t ≤ X.E * (Q/d)^(1 + 1 / exponent s : ℝ) + A := by
  obtain ⟨B,hB,ha⟩ := absorb (zero_lt_one.trans hs) hdr
  let W (n : ℕ) := exp (2*r*freq n^(1/s:ℝ)) * X.e n 0
  have hw' : Summable W := hw
  have hw₀ (n : ℕ) : 0 ≤ W n := mul_nonneg (exp_pos _).le (X.e_nonneg ..)
  have hC : 0 < X.C := zero_lt_one.trans_le h.C_ge
  have hwB := hw'.hasSum.mul_left (X.C*B)
  refine ⟨X.C*B * ∑' n, W n, mul_nonneg (by positivity) (tsum_nonneg hw₀), ?_⟩
  intro Q t hQ ht hm
  let Z := (Q/d)^(1 + 1 / exponent s : ℝ)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hl := (h.energy t ht).mul_right Z
  have hu := hl.add hwB
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_self X.E (by positivity : 0 ≤ (X.c t - 1)^2 / 2)) hZ) _)
  rw [← hu.tsum_eq, ← (h.mass t ht).tsum_eq]
  refine (h.mass t ht).summable.tsum_le_tsum (fun n => ?_) hu.summable
  change freq n ^ 2 * X.e n t ≤ X.e n t * Z + X.C*B * W n
  have hx := freq_pos n
  rcases le_or_gt (Q / freq n) (d * freq n^(1/s:ℝ)) with he|he
  · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (X.e_nonneg n t) hZ))
    calc
      _ ≤ freq n ^ 2 * (X.C * X.e n 0 * exp (d * freq n^(1/s:ℝ))) := by
          apply mul_le_mul_of_nonneg_left ((hm n).trans ?_) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
            (mul_nonneg hC.le (X.e_nonneg ..))
      _ = X.C * X.e n 0 * (freq n ^ 2 * exp (d * freq n^(1/s:ℝ))) := by ring
      _ ≤ X.C * X.e n 0 * (B * exp (2*r*freq n^(1/s:ℝ))) :=
          mul_le_mul_of_nonneg_left (ha _ hx) (mul_nonneg hC.le (X.e_nonneg ..))
      _ = X.C * B * W n := by unfold W; ring
  · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw₀ n)))
    rw [mul_comm _ (X.e n t)]
    exact mul_le_mul_of_nonneg_left (below hs hd hx he) (X.e_nonneg ..)

#print axioms Valid.split

end Kirchhoff.Necessary.Flow
