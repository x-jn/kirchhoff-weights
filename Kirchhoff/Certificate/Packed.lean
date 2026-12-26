module

public import Kirchhoff.Certificate.Step
public import Kirchhoff.Certificate.PackedPolynomial
public import Kirchhoff.Certificate.Reflection

@[expose] public section

/-!
# Packed Taylor series

A prefix of balls has three packed integer polynomials, tracking its
midpoints, absolute midpoints and sizes. At each degree, one product
computes the exact raw midpoint. The raw radius is the difference between
the product of the sizes and the product of the absolute midpoints.

Signed digits have room for every term in a degree-42 coefficient under a
checked size bound. Above this bound, or outside the computed prefixes,
the algorithm uses the ordinary convolution. Both branches implement the
same arithmetic, including the two extra ticks in the final rounding.
-/

namespace Kirchhoff.Certificate.Packed

open Taylor (atD Scheme)

private theorem radix_pos : 0 < radix := by decide +kernel

/-- The lower digits contribute less than half a unit to the next place. -/
theorem poly_small {a : ℕ → ℤ} {n : ℕ} (ha : ∀ i < n, 2 * |a i| < radix) :
    2 * |poly radix a n| < radix ^ n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    have hlo := ih fun i hi => ha i (Nat.lt_succ_of_lt hi)
    have hhi := Int.le_sub_one_of_lt (ha n (Nat.lt_succ_self _))
    have hp : 0 < radix ^ n := pow_pos radix_pos n
    rw [poly_succ]
    calc
      2 * |poly radix a n + a n * radix ^ n|
          ≤ 2 * |poly radix a n| + 2 * |a n| * radix ^ n := by
            rw [mul_assoc (2 : ℤ) |a n|, ← mul_add]
            apply mul_le_mul_of_nonneg_left _ (by decide)
            simpa only [abs_mul, abs_of_pos hp] using abs_add_le (poly radix a n) (a n * radix ^ n)
      _ < radix ^ n + (radix - 1) * radix ^ n :=
        add_lt_add_of_lt_of_le hlo (mul_le_mul_of_nonneg_right hhi hp.le)
      _ = radix ^ (n + 1) := by rw [pow_succ]; ring

/-- Recover a coefficient of an arbitrary integer with the prescribed
residue. More significant digits need no size bound. -/
theorem extract_of_residue {z : ℤ} {a : ℕ → ℤ} {k : ℕ}
    (ha : ∀ i ≤ k, 2 * |a i| < radix)
    (hz : radix ^ (k+1) ∣ z - poly radix a (k+1)) : extract z k = a k := by
  obtain ⟨v, hv⟩ := hz
  rw [poly_succ, pow_succ] at hv
  have hp : 0 < radix ^ k := pow_pos radix_pos k
  have hl : 2 * |poly radix a k| < radix ^ k := poly_small fun i hi => ha i hi.le
  have hc := ha k le_rfl
  have hshift : 2 * z + radix ^ k =
      (2 * poly radix a k + radix ^ k) + 2 * radix ^ k * (a k + radix * v) := by
    rw [sub_eq_iff_eq_add.mp hv]
    ring
  have hlow : (2 * poly radix a k + radix ^ k) / (2 * radix ^ k) = 0 := by
    have h₁ := le_abs_self (poly radix a k)
    have h₂ := neg_le_abs (poly radix a k)
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have heven : 2 * (radix / 2) = radix := by decide +kernel
  have hmid : (a k + radix / 2) % radix = a k + radix / 2 := by
    have h₁ := le_abs_self (a k)
    have h₂ := neg_le_abs (a k)
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [extract_eq_digit, digit, hshift,
    Int.add_mul_ediv_left _ _ (Int.mul_pos (by decide) hp).ne', hlow, zero_add,
    add_right_comm (a k), Int.add_mul_emod_self_left, hmid, add_sub_cancel_right]

/-- The size limit is checked when appending a coefficient. -/
def cap : ℤ := 2 ^ 250

private theorem cap_nonneg : 0 ≤ cap := by decide +kernel

private theorem conv_bound {a b : ℕ → ℤ} {n m k : ℕ}
    (ha : ∀ i < n, |a i| ≤ cap) (hb : ∀ i < m, |b i| ≤ cap)
    (hn : k < n) (hm : k < m) (hk : k ≤ 42) :
    |conv a b k| ≤ 43 * (cap * cap) := by
  have hpartial (j : ℕ) (hj : j ≤ k+1) :
      |∑ i ∈ Finset.range j, a i * b (k - i)| ≤ (j : ℤ) * (cap * cap) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Int.natCast_succ, add_mul, one_mul]
      refine (abs_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
      rw [abs_mul]
      exact mul_le_mul (ha j (by omega)) (hb _ (by omega)) (abs_nonneg _) cap_nonneg
  exact (hpartial (k + 1) le_rfl).trans
    (mul_le_mul_of_nonneg_right (by omega) (mul_nonneg cap_nonneg cap_nonneg))

private theorem radix_margin : 4 * (43 * (cap * cap)) < radix := by decide +kernel

/-- Decoding the product agrees with direct convolution on any shared prefix. -/
theorem extract_mul {a b : ℕ → ℤ} {n m k : ℕ}
    (ha : ∀ i < n, |a i| ≤ cap) (hb : ∀ i < m, |b i| ≤ cap)
    (hn : k < n) (hm : k < m) (hk : k ≤ 42) :
    extract (poly radix a n * poly radix b m) k = conv a b k := by
  refine extract_of_residue ?_ (dvd_mixed_mul_sub_poly_conv radix a b hn hm)
  intro i hi
  have h := conv_bound ha hb (hi.trans_lt hn) (hi.trans_lt hm) (hi.trans hk)
  have hr := radix_margin
  have hnn := abs_nonneg (conv a b i)
  omega

/-- Subtracting the two unrounded products also preserves all retained digits. -/
theorem extract_mul_sub {a b c d : ℕ → ℤ} {n m k : ℕ}
    (ha : ∀ i < n, |a i| ≤ cap) (hb : ∀ i < m, |b i| ≤ cap)
    (hc : ∀ i < n, |c i| ≤ cap) (hd : ∀ i < m, |d i| ≤ cap)
    (hn : k < n) (hm : k < m) (hk : k ≤ 42) :
    extract (poly radix a n * poly radix b m - poly radix c n * poly radix d m) k =
      conv a b k - conv c d k := by
  let f := fun i => conv a b i - conv c d i
  have hf : poly radix f (k+1) =
      poly radix (conv a b) (k+1) - poly radix (conv c d) (k+1) := by
    simp only [poly, f, sub_mul, Finset.sum_sub_distrib]
  apply extract_of_residue (a := f)
  · intro i hi
    have h₁ := conv_bound ha hb (hi.trans_lt hn) (hi.trans_lt hm) (hi.trans hk)
    have h₂ := conv_bound hc hd (hi.trans_lt hn) (hi.trans_lt hm) (hi.trans hk)
    have hr := radix_margin
    dsimp only [f]
    have ht := abs_add_le (conv a b i) (-(conv c d i))
    rw [← sub_eq_add_neg, abs_neg] at ht
    omega
  · rw [hf, sub_sub_sub_comm]
    exact dvd_sub (dvd_mixed_mul_sub_poly_conv radix a b hn hm)
      (dvd_mixed_mul_sub_poly_conv radix c d hn hm)

/-- Executable representation. The array supplies coefficients on the
fallback path and specifies the value of every operation. -/
structure Series where
  arr : Array B
  n : ℕ
  mid : ℤ
  mag : ℤ
  sz : ℤ
  total : B
  prevTotal : B
  valid : Bool

namespace Series

def empty : Series := ⟨#[], 0, 0, 0, 0, 0, 0, true⟩

def push (s : Series) (c : B) : Series where
  arr := s.arr.push c
  n := s.n + 1
  mid := s.mid + (c.m <<< (512 * s.n))
  mag := s.mag + (|c.m| <<< (512 * s.n))
  sz := s.sz + (c.size <<< (512 * s.n))
  total := s.total + c
  prevTotal := s.total
  valid := s.valid && decide (0 ≤ c.r ∧ c.size ≤ cap)

def dot (s t : Series) (k : ℕ) : B :=
  if s.valid = true ∧ t.valid = true ∧ k < s.n ∧ k < t.n ∧ k ≤ 42 then
    ⟨extractRounded (s.mid * t.mid) k, extractRounded (s.sz * t.sz - s.mag * t.mag) k + 2⟩
  else
    B.dot (atD s.arr) (atD t.arr) k

def sum (s : Series) (n : ℕ) : B :=
  if n + 1 = s.n then s.prevTotal
  else if n = s.n then s.total else B.sum (atD s.arr) n

/-- Prefixes are certified by construction. The guard is needed only for
digit separation, never for correctness of the reference fallback. -/
structure Inv (s : Series) : Prop where
  length : s.n = s.arr.size
  mid : s.mid = poly radix (fun i => (atD s.arr i).m) s.n
  mag : s.mag = poly radix (fun i => |(atD s.arr i).m|) s.n
  sz : s.sz = poly radix (fun i => (atD s.arr i).size) s.n
  total : s.total = B.sum (atD s.arr) s.n
  prevTotal : ∀ n, n + 1 = s.n → s.prevTotal = B.sum (atD s.arr) n
  bound : s.valid = true → ∀ i < s.n, 0 ≤ (atD s.arr i).r ∧ (atD s.arr i).size ≤ cap

theorem inv_empty : empty.Inv := by
  constructor <;> simp [empty, poly, B.sum]

private theorem atD_old (a : Array B) (c : B) {i : ℕ} (hi : i < a.size) :
    atD (a.push c) i = atD a i := by
  simp [atD, Array.getElem?_push, hi.ne]

private theorem atD_last (a : Array B) (c : B) : atD (a.push c) a.size = c := by
  simp [atD]

private theorem poly_push (a : Array B) (g : B → ℤ) (c : B) :
    poly radix (fun i => g (atD (a.push c) i)) (a.size + 1) =
      poly radix (fun i => g (atD a i)) a.size + (g c <<< (512 * a.size)) := by
  rw [poly_succ, atD_last, Int.shiftLeft_eq, pow_mul]
  apply congrArg (· + g c * radix ^ a.size)
  apply Finset.sum_congr rfl
  intro i hi
  simp only [atD_old a c (Finset.mem_range.mp hi)]

private theorem sum_push_prefix (a : Array B) (c : B) (n : ℕ) (hn : n ≤ a.size) :
    B.sum (atD (a.push c)) n = B.sum (atD a) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change B.sum _ n + atD _ n = B.sum _ n + atD _ n
      rw [ih (by omega), atD_old a c hn]

private theorem sum_push (a : Array B) (c : B) :
    B.sum (atD (a.push c)) (a.size + 1) = B.sum (atD a) a.size + c := by
  change B.sum _ a.size + atD _ a.size = _
  rw [sum_push_prefix _ _ _ le_rfl, atD_last]

theorem Inv.push {s : Series} (hs : s.Inv) (c : B) : (s.push c).Inv := by
  constructor
  · simp [Series.push, hs.length]
  · simp only [Series.push, hs.mid, hs.length]
    exact (poly_push s.arr B.m c).symm
  · simp only [Series.push, hs.mag, hs.length]
    exact (poly_push s.arr (fun x => |x.m|) c).symm
  · simp only [Series.push, hs.sz, hs.length]
    exact (poly_push s.arr B.size c).symm
  · simp only [Series.push, hs.total, hs.length, sum_push]
  · intro n hn
    change n + 1 = s.n + 1 at hn
    rw [Nat.succ.inj hn]
    simp only [Series.push, hs.total, hs.length, sum_push_prefix _ _ _ le_rfl]
  · simp only [Series.push, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨hv, hc⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · rw [atD_old _ _ (hs.length ▸ h)]
      exact hs.bound hv i h
    · rw [h, hs.length, atD_last]
      exact hc

theorem sum_eq_sum {s : Series} (hs : s.Inv) (n : ℕ) :
    s.sum n = B.sum (atD s.arr) n := by
  unfold sum
  split
  · exact hs.prevTotal _ ‹_›
  · split
    · subst n; exact hs.total
    · rfl

theorem Inv.abs_le_cap {s : Series} (hs : s.Inv) (hv : s.valid = true) :
    ∀ i < s.n, |(atD s.arr i).m| ≤ cap := by
  intro i hi
  obtain ⟨hr, hb⟩ := hs.bound hv i hi
  exact (le_add_of_nonneg_right hr).trans hb

theorem Inv.size_le_cap {s : Series} (hs : s.Inv) (hv : s.valid = true) :
    ∀ i < s.n, |(atD s.arr i).size| ≤ cap := by
  intro i hi
  obtain ⟨hr, hb⟩ := hs.bound hv i hi
  rw [abs_of_nonneg (show 0 ≤ (atD s.arr i).size from add_nonneg (abs_nonneg _) hr)]
  exact hb

private theorem radius_identity (a b : ℕ → B) (k : ℕ) :
    (B.sum (fun i => (a i).rawMul (b (k - i))) (k + 1)).r =
      conv (fun i => (a i).size) (fun i => (b i).size) k -
        conv (fun i => |(a i).m|) (fun i => |(b i).m|) k := by
  rw [B.sum_r, conv, conv, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [B.rawMul, B.size]
  ring

theorem dot_eq_dot {s t : Series} (hs : s.Inv) (ht : t.Inv) (k : ℕ) :
    s.dot t k = B.dot (atD s.arr) (atD t.arr) k := by
  unfold dot
  split
  · rename_i h
    obtain ⟨sv, tv, ks, kt, hk⟩ := h
    have smag : ∀ i < s.n, |(|(atD s.arr i).m|)| ≤ cap := by
      simpa only [abs_abs] using hs.abs_le_cap sv
    have tmag : ∀ i < t.n, |(|(atD t.arr i).m|)| ≤ cap := by
      simpa only [abs_abs] using ht.abs_le_cap tv
    rw [hs.mid, ht.mid, hs.sz, ht.sz, hs.mag, ht.mag, extractRounded_eq, extractRounded_eq,
      ← extract_eq_digit, ← extract_eq_digit,
      extract_mul (hs.abs_le_cap sv) (ht.abs_le_cap tv) ks kt hk,
      extract_mul_sub (hs.size_le_cap sv) (ht.size_le_cap tv) smag tmag ks kt hk,
      B.dot, B.round, B.sum_m, radius_identity]
    rfl
  · rfl

end Series

/-- Every coefficient history reachable by the recurrence carries its
array correspondence and the bounds for its fast path. -/
abbrev Certified := {s : Series // s.Inv}

def scheme : Scheme Certified where
  empty := ⟨Series.empty, Series.inv_empty⟩
  push s c := ⟨s.val.push c, s.property.push c⟩
  dot s t k := s.val.dot t.val k
  square s k := s.val.dot s.val k
  sum s n := s.val.sum n

def coeffs (s : Certified) : Array B := s.val.arr

theorem scheme_sound : scheme.Sound coeffs :=
  ⟨rfl, fun _ _ => rfl, fun s t => Series.dot_eq_dot s.property t.property,
   fun s => Series.dot_eq_dot s.property s.property, fun s => Series.sum_eq_sum s.property⟩

end Kirchhoff.Certificate.Packed
