module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Integer products of packed polynomial prefixes

Packing coefficients at a common radix turns a product of two prefixes
into a Cauchy product modulo the next power of the radix. The identity
uses only integer arithmetic. Bounds ensuring that neighbouring digits
do not interfere belong to the decoding step.
-/

namespace Kirchhoff.Certificate.Packed

open Finset

/-- Evaluate the first `n` coefficients at the packing radix, starting at degree zero. -/
def poly (B : ℤ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, a i * B ^ i

theorem poly_succ (B : ℤ) (a : ℕ → ℤ) (n : ℕ) :
    poly B a (n + 1) = poly B a n + a n * B ^ n :=
  sum_range_succ _ _

/-- Dropping the tail of a prefix preserves all lower base-`B` residues. -/
theorem dvd_poly_sub_poly (B : ℤ) (a : ℕ → ℤ) {n m : ℕ} (h : m ≤ n) :
    B ^ m ∣ poly B a n - poly B a m := by
  rw [poly, poly, ← sum_Ico_eq_sub _ h]
  exact dvd_sum fun _ hi => dvd_mul_of_dvd_right (pow_dvd_pow B (mem_Ico.mp hi).1) _

/-- The coefficient of degree `k` in the product, before any rounding. -/
def conv (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), a i * b (k - i)

/-- Reindex by the degree of the left factor. -/
theorem poly_conv (B : ℤ) (a b : ℕ → ℤ) (n : ℕ) :
    poly B (conv a b) n =
      ∑ i ∈ range n, ∑ j ∈ range (n - i), (a i * B ^ i) * (b j * B ^ j) := by
  rw [← sum_range_diag_flip n (fun i j => (a i * B ^ i) * (b j * B ^ j))]
  refine sum_congr rfl ?_
  intro k _
  rw [conv, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [mul_mul_mul_comm (a i) (B ^ i), ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Every omitted product has total degree at least `n`. -/
theorem dvd_mul_sub_poly_conv (B : ℤ) (a b : ℕ → ℤ) (n : ℕ) :
    B ^ n ∣ poly B a n * poly B b n - poly B (conv a b) n := by
  rw [poly_conv, poly, poly, sum_mul, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [mul_sum, ← sum_Ico_eq_sub _ (Nat.sub_le n i)]
  apply dvd_sum
  intro j hj
  have h := (mem_Ico.mp hj).1
  rw [mul_mul_mul_comm (a i) (B ^ i), ← pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow B (show n ≤ i + j by omega)) _

/-- Prefixes of different lengths can share the shorter modular product. -/
theorem dvd_mixed_mul_sub_poly_conv (B : ℤ) (a b : ℕ → ℤ) {k n m : ℕ}
    (hn : k ≤ n) (hm : k ≤ m) :
    B ^ k ∣ poly B a n * poly B b m - poly B (conv a b) k := by
  have h₁ := dvd_mul_of_dvd_left (dvd_poly_sub_poly B a hn) (poly B b m)
  have h₂ := dvd_mul_of_dvd_right (dvd_poly_sub_poly B b hm) (poly B a k)
  rw [sub_mul] at h₁
  rw [mul_sub] at h₂
  simpa only [sub_add_sub_cancel] using
    dvd_add (dvd_add h₁ h₂) (dvd_mul_sub_poly_conv B a b k)

end Kirchhoff.Certificate.Packed
