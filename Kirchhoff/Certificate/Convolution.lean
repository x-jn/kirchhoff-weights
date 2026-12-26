module

public import Kirchhoff.Certificate.Interval
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Fixed-point Taylor coefficients

All integer products in a coefficient of a Cauchy product share the same
denominator. We therefore add the raw products before rounding once. All
prefixes, including the empty prefix, have a computable left-to-right sum.
-/

namespace Kirchhoff.Certificate.B

/-- Sum the first `n` entries. The upper bound is exclusive. -/
def sum (a : ℕ → B) : ℕ → B :=
  Nat.rec 0 fun i s => s + a i

/-- Coefficient of degree `k`, with both series in the original scale. -/
def dot (a b : ℕ → B) (k : ℕ) : B :=
  (sum (fun i => (a i).rawMul (b (k - i))) (k + 1)).round

/-- Exploit the reflection `i ↔ k - i` when the two series agree. -/
def dotSelf (a : ℕ → B) (k : ℕ) : B :=
  let f := fun i => (a i).rawMul (a (k - i))
  let left := sum f ((k + 1) / 2)
  let middle := if k % 2 = 0 then f (k / 2) else (⟨0, 0⟩ : B)
  (left + left + middle).round

theorem sum_m (a : ℕ → B) (n : ℕ) :
    (sum a n).m = ∑ i ∈ Finset.range n, (a i).m := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem sum_r (a : ℕ → B) (n : ℕ) :
    (sum a n).r = ∑ i ∈ Finset.range n, (a i).r := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private theorem split_reflected (f : ℕ → ℤ) (k : ℕ) (h : ∀ i ≤ k, f (k - i) = f i) :
    (∑ i ∈ Finset.range (k + 1), f i) =
      (∑ i ∈ Finset.range ((k + 1) / 2), f i) + (∑ i ∈ Finset.range ((k + 1) / 2), f i) +
        if k % 2 = 0 then f (k / 2) else 0 := by
  let n := (k + 1) / 2
  let d := k + 1 - n
  have hd : d + n = k + 1 := by omega
  have htail : (∑ i ∈ Finset.range n, f (d + i)) = ∑ i ∈ Finset.range n, f i := by
    refine Eq.trans ?_ (Finset.sum_range_reflect f n)
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show n - 1 - i = k - (d + i) by omega, h (d + i) (by omega)]
  change (∑ i ∈ Finset.range (k + 1), f i) =
    (∑ i ∈ Finset.range n, f i) + (∑ i ∈ Finset.range n, f i) +
      if k % 2 = 0 then f (k / 2) else 0
  rw [← hd, Finset.sum_range_add, htail]
  by_cases he : k % 2 = 0
  · rw [ite_eq_left he, show d = n + 1 by omega, Finset.sum_range_succ, show k / 2 = n by omega]
    ring
  · rw [ite_eq_right he, show d = n by omega, add_zero]

theorem rawMul_comm (a b : B) : a.rawMul b = b.rawMul a := by
  unfold rawMul size
  congr 1 <;> ring

theorem dotSelf_eq_dot (a : ℕ → B) (k : ℕ) : dotSelf a k = dot a a k := by
  let f := fun i => (a i).rawMul (a (k - i))
  let n := (k + 1) / 2
  let middle := if k % 2 = 0 then f (k / 2) else (⟨0, 0⟩ : B)
  have hf (i : ℕ) (hi : i ≤ k) : f (k - i) = f i := by
    dsimp only [f]
    rw [Nat.sub_sub_self hi, rawMul_comm]
  apply congrArg round
  suffices h : (sum f n + sum f n + middle) = sum f (k + 1) from h
  have heq (a b : B) (hm : a.m = b.m) (hr : a.r = b.r) : a = b := by
    cases a; cases b; congr
  apply heq
  · change (sum f n).m + (sum f n).m + middle.m = _
    rw [sum_m, sum_m f (k + 1), split_reflected _ k (fun i hi => congrArg m (hf i hi))]
    dsimp only [middle]
    split <;> rfl
  · change (sum f n).r + (sum f n).r + middle.r = _
    rw [sum_r, sum_r f (k + 1), split_reflected _ k (fun i hi => congrArg r (hf i hi))]
    dsimp only [middle]
    split <;> rfl

variable {a b : ℕ → B} {x y : ℕ → ℝ} {k n : ℕ}

theorem encloses_sum (hx : ∀ i < n, (a i).Encloses (x i)) :
    (sum a n).Encloses (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact encloses_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => hx i (Nat.lt_succ_of_lt hi)).add (hx n (Nat.lt_succ_self _))

theorem mem_sum (hx : ∀ i < n, (a i).Mem (x i)) :
    (sum a n).Mem (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact mem_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => hx i (Nat.lt_succ_of_lt hi)).add (hx n (Nat.lt_succ_self _))

theorem mem_dot (hx : ∀ i ≤ k, (a i).Mem (x i)) (hy : ∀ i ≤ k, (b i).Mem (y i)) :
    (dot a b k).Mem (∑ i ∈ Finset.range (k + 1), x i * y (k - i)) := by
  apply mem_round
  rw [Finset.sum_mul, Finset.sum_mul]
  apply encloses_sum
  intro i hi
  exact (hx i (Nat.le_of_lt_succ hi)).rawMul (hy _ (Nat.sub_le _ _))

theorem mem_dotSelf (hx : ∀ i ≤ k, (a i).Mem (x i)) :
    (dotSelf a k).Mem (∑ i ∈ Finset.range (k + 1), x i * x (k - i)) := by
  rw [dotSelf_eq_dot]
  exact mem_dot hx hx

/-- A degree-42 test including both signs, nonconstant radii and a central term. -/
example :
    dotSelf (fun i => ⟨((i : ℤ) - 20) * unit, i * 100⟩) 42 =
      ⟨-6579 * unit, 1852202⟩ := by decide +kernel

end Kirchhoff.Certificate.B
