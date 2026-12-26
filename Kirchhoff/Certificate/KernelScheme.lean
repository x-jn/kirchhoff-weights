module

public import Kirchhoff.Certificate.Packed

@[expose] public section

/-!
# Reduction of Taylor sweeps with integer literals

The arithmetic definitions below reduce by the ordinary kernel rules for
literals and recursors. Each operation is proved equal to the corresponding
operation of the signed fixed-point or packed series calculation.
-/

namespace Kirchhoff.Certificate.KernelTaylor

open Packed Taylor

noncomputable section

/-- Signed right shift, using only the natural-number primitive in each branch. -/
def shrink (z : ℤ) : ℤ :=
  Int.rec (fun n => Int.ofNat (Nat.shiftRight n 196))
    (fun n => Int.negSucc (Nat.shiftRight n 196)) z

theorem shrink_eq (z : ℤ) : shrink z = z / unit := by
  have : shrink z = z >>> 196 := by cases z <;> rfl
  rw [this, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rfl

def shift (z : ℤ) (k : ℕ) : ℤ :=
  Int.rec (fun n => Int.ofNat (Nat.shiftLeft n k))
    (fun n => Int.negSucc (Nat.sub (Nat.shiftLeft (Nat.add n 1) k) 1)) z

theorem shift_eq (z : ℤ) (k : ℕ) : shift z k = z <<< k := by cases z <;> rfl

def trunc (z : ℤ) (k : ℕ) : ℤ :=
  Int.rec (fun n => Int.ofNat (Nat.div n k))
    (fun n => Int.negOfNat_k (Nat.div (Nat.add n 1) k)) z

theorem trunc_eq (z : ℤ) (k : ℕ) : trunc z k = z.tdiv k := by
  cases z <;> simp only [trunc, Int.negOfNat_k_eq] <;> rfl

def add (a b : B) : B := ⟨Int.add_k a.m b.m, Int.add_k a.r b.r⟩

theorem add_eq (a b : B) : add a b = a + b := by
  rw [add, Int.add_k_eq, Int.add_k_eq]
  rfl

/-- On nonnegative radii a single shift suffices for the product error.
Other radii retain the signed definition, so the equality is unrestricted. -/
def radius (a b : B) : ℤ :=
  let fallback := (|a.m| * b.r + a.r * b.size) / unit + 2
  Int.rec
    (fun ar => Int.rec
      (fun br => Int.ofNat (Nat.add 2 (Nat.shiftRight
        (Nat.add (Nat.mul (Int.natAbs_k a.m) br)
          (Nat.mul ar (Nat.add (Int.natAbs_k b.m) br))) 196)))
      (fun _ => fallback) b.r)
    (fun _ => fallback) a.r

theorem radius_eq (a b : B) :
    radius a b = (|a.m| * b.r + a.r * b.size) / unit + 2 := by
  rcases a with ⟨m, r⟩
  rcases b with ⟨n, s⟩
  cases r with
  | negSucc => rfl
  | ofNat r =>
    cases s with
    | negSucc => rfl
    | ofNat s =>
      simp only [radius, B.size, Int.ofNat_eq_natCast, Int.natAbs_k_eq,
        Nat.add_eq, Nat.mul_eq, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow,
        Int.natCast_add, Int.natCast_ediv, Int.natCast_mul, Int.natCast_natAbs, Int.natCast_pow]
      rw [add_comm]
      rfl

def mul (a b : B) : B := ⟨shrink (Int.mul_k a.m b.m), radius a b⟩

theorem mul_eq (a b : B) : mul a b = a * b := by
  rw [mul, Int.mul_k_eq, shrink_eq, radius_eq]
  rfl

def quotientRadius (r : ℤ) (k : ℕ) : ℤ :=
  Int.rec (fun n => Int.ofNat (Nat.add (Nat.div n k) 2)) (fun _ => r / k + 2) r

theorem quotientRadius_eq (r : ℤ) (k : ℕ) : quotientRadius r k = r / k + 2 := by
  cases r <;> rfl

def divNat (a : B) (k : ℕ) : B :=
  ⟨trunc a.m k, quotientRadius a.r k⟩

theorem divNat_eq (a : B) (k : ℕ) : divNat a k = a.divNat k := by
  rw [divNat, trunc_eq, quotientRadius_eq]
  rfl

/-- Test the carry bound without computing any negative intermediate values. -/
def within (c : B) : Bool :=
  Int.rec (fun r => Nat.ble (Nat.add (Int.natAbs_k c.m) r) (2 ^ 250))
    (fun _ => false) c.r

theorem within_eq (c : B) : within c = decide (0 ≤ c.r ∧ c.size ≤ cap) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rcases c with ⟨m, r⟩
  cases r with
  | ofNat n =>
    simp only [within, Nat.ble_eq, Nat.add_eq, Int.natAbs_k_eq,
      B.size, Int.ofNat_eq_natCast]
    have he : ((2 ^ 250 : ℕ) : ℤ) = cap := by rw [Int.natCast_pow]; rfl
    rw [← he, ← Int.natCast_natAbs, ← Int.natCast_add]
    rw [and_iff_right (Int.natCast_nonneg n), Int.ofNat_le]
  | negSucc n =>
    simp [within, Int.negSucc_eq]
    omega

/-- Append a nonnegative digit by shifting and adding natural numbers.
The negative case keeps this an identity on all integer inputs. -/
def storeNat (z : ℤ) (v i : ℕ) : ℤ :=
  Int.rec (fun n => Int.ofNat (Nat.add n (Nat.shiftLeft v i)))
    (fun _ => z + ((v : ℤ) <<< i)) z

theorem storeNat_eq (z : ℤ) (v i : ℕ) :
    storeNat z v i = z + ((v : ℤ) <<< i) := by cases z <;> rfl

def storeSize (z : ℤ) (c : B) (i : ℕ) : ℤ :=
  Int.rec (fun r => storeNat z (Nat.add (Int.natAbs_k c.m) r) i)
    (fun _ => z + (c.size <<< i)) c.r

theorem storeSize_eq (z : ℤ) (c : B) (i : ℕ) :
    storeSize z c i = z + (c.size <<< i) := by
  rcases c with ⟨m, r⟩
  cases r with
  | ofNat r =>
    simp only [storeSize, storeNat_eq, Int.natAbs_k_eq, Nat.add_eq,
      Int.natCast_add, Int.natCast_natAbs]
    rfl
  | negSucc => rfl

def append (s : Series) (c : B) : Series where
  arr := s.arr.push c
  n := Nat.add s.n 1
  mid := Int.add_k s.mid (shift c.m (Nat.mul 512 s.n))
  mag := storeNat s.mag (Int.natAbs_k c.m) (Nat.mul 512 s.n)
  sz := storeSize s.sz c (Nat.mul 512 s.n)
  total := add s.total c
  prevTotal := s.total
  valid := s.valid && within c

theorem append_eq (s : Series) (c : B) : append s c = s.push c := by
  simp only [append, Int.add_k_eq, shift_eq, storeSize_eq, storeNat_eq, Int.natAbs_k_eq,
    Int.natCast_natAbs, add_eq, within_eq]
  rfl

def usable (s t : Series) (k : ℕ) : Bool :=
  s.valid && t.valid && Nat.blt k s.n && Nat.blt k t.n && Nat.ble k 42

theorem usable_iff (s t : Series) (k : ℕ) : usable s t k = true ↔
    s.valid = true ∧ t.valid = true ∧ k < s.n ∧ k < t.n ∧ k ≤ 42 := by
  simp [usable, and_assoc, Nat.blt_eq, Nat.ble_eq]

/-- A packed radius is a difference of nonnegative products. Perform
the subtraction before extracting the rounded digit, combining its
centring constant with the two-tick allowance. -/
def radiusDigit (z k : ℕ) : ℤ :=
  Int.subNatNat_k (Nat.land (Nat.shiftRight
      (Nat.add (Nat.shiftRight (Nat.mul 2 z) (Nat.mul 512 k)) (2 ^ 512 + 1)) 197)
      (2 ^ 316 - 1)) (2 ^ 315 - 2)

theorem radiusDigit_eq (z k : ℕ) :
    radiusDigit z k = extractRounded z k + 2 := by
  rw [← extractKernel_eq]
  change radiusDigit z k = extractKernel (.ofNat z) k + 2
  simp only [radiusDigit, extractKernel, Int.subNatNat_k_eq, Int.subNatNat_eq_coe]
  have he : (2 ^ 315 - 2 : ℕ) + 2 = 2 ^ 315 := by decide +kernel
  generalize (2 ^ 315 - 2 : ℕ) = l at *
  generalize (2 ^ 315 : ℕ) = r at *
  omega

private theorem mag_bounds {s : Series} (hs : s.Inv) (hv : s.valid = true) :
    0 ≤ s.mag ∧ s.mag ≤ s.sz := by
  have hrad : 0 ≤ radix := by decide +kernel
  rw [hs.mag, hs.sz, poly, poly]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hrad i)
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (hs.bound hv i (Finset.mem_range.mp hi)).1)
      (pow_nonneg hrad i)

def radProduct (s t : Series) : ℕ :=
  Nat.sub (Nat.mul (Int.natAbs_k s.sz) (Int.natAbs_k t.sz))
    (Nat.mul (Int.natAbs_k s.mag) (Int.natAbs_k t.mag))

theorem radProduct_eq (s t : Certified)
    (hs : s.val.valid = true) (ht : t.val.valid = true) :
    (radProduct s.val t.val : ℤ) = s.val.sz * t.val.sz - s.val.mag * t.val.mag := by
  have h₁ := mag_bounds s.property hs
  have h₂ := mag_bounds t.property ht
  have hl := mul_le_mul h₁.2 h₂.2 h₂.1 (h₁.1.trans h₁.2)
  have ha : ((s.val.sz.natAbs * t.val.sz.natAbs : ℕ) : ℤ) = s.val.sz * t.val.sz := by
    rw [Int.natCast_mul, Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg (h₁.1.trans h₁.2), abs_of_nonneg (h₂.1.trans h₂.2)]
  have hb : ((s.val.mag.natAbs * t.val.mag.natAbs : ℕ) : ℤ) = s.val.mag * t.val.mag := by
    rw [Int.natCast_mul, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg h₁.1,
      abs_of_nonneg h₂.1]
  simp only [radProduct, Int.natAbs_k_eq, Nat.mul_eq, Nat.sub_eq]
  rw [Int.ofNat_sub, ha, hb]
  exact Int.ofNat_le.mp (by rw [ha, hb]; exact hl)

def dot (s t : Certified) (k : ℕ) : B :=
  Bool.rec (B.dot (atD s.val.arr) (atD t.val.arr) k)
    (B.mk (extractKernel (Int.mul_k s.val.mid t.val.mid) k)
      (radiusDigit (radProduct s.val t.val) k))
    (usable s.val t.val k)

theorem dot_eq (s t : Certified) (k : ℕ) : dot s t k = s.val.dot t.val k := by
  unfold dot Series.dot
  split
  · rename_i h
    rw [(usable_iff s.val t.val k).mpr h]
    simp only [extractKernel_eq, Int.mul_k_eq, radiusDigit_eq, radProduct_eq s t h.1 h.2.1]
    rfl
  · rename_i h
    have h' : usable s.val t.val k = false :=
      Bool.eq_false_iff.mpr (mt (usable_iff s.val t.val k).mp h)
    rw [h']

def push (s : Certified) (c : B) : Certified :=
  ⟨append s.val c, by rw [append_eq]; exact s.property.push c⟩

def scheme : Scheme Certified where
  empty := Packed.scheme.empty
  push := push
  dot s t := dot s t
  square s := dot s s
  sum := Packed.scheme.sum

theorem scheme_eq : scheme = Packed.scheme := by
  have hp : push = Packed.scheme.push := by
    funext s c
    exact Subtype.ext (append_eq s.val c)
  have hd : dot = fun s t : Certified => Series.dot s.val t.val :=
    funext fun s => funext fun t => funext (dot_eq s t)
  rw [scheme, hp, hd]
  rfl

theorem scheme_sound : scheme.Sound Packed.coeffs := by
  rw [scheme_eq]
  exact Packed.scheme_sound

/-! ### Fixed columns

There are eight position rows and two integrals. The following records
give direct projections for all columns used in the recurrence. -/

structure Pair (α : Type) where
  p0 : α
  p1 : α

structure Eight (α : Type) where
  r0 : α
  r1 : α
  r2 : α
  r3 : α
  r4 : α
  r5 : α
  r6 : α
  r7 : α

def Pair.get {α : Type} (p : Pair α) (i : Fin 2) : α :=
  if i = 0 then p.p0 else p.p1

def Eight.get {α : Type} (p : Eight α) (i : Fin 8) : α :=
  match i.val with
  | 0 => p.r0
  | 1 => p.r1
  | 2 => p.r2
  | 3 => p.r3
  | 4 => p.r4
  | 5 => p.r5
  | 6 => p.r6
  | _ => p.r7

structure Rows where
  q : Eight Certified
  d : Eight B
  integ : Pair B

structure Derived where
  sq : Pair Certified
  stiff : Certified
  delta : Pair Certified

structure Table where
  rows : Rows
  aux : Derived

def init (u : State B) (dt : B) : Table :=
  let e := scheme.empty
  let start := fun i => push (push e (u.q i)) (mul dt (u.d i))
  ⟨⟨⟨start 0, start 1, start 2, start 3, start 4, start 5, start 6, start 7⟩,
     ⟨u.d 0, u.d 1, u.d 2, u.d 3, u.d 4, u.d 5, u.d 6, u.d 7⟩,
     ⟨u.integ 0, u.integ 1⟩⟩, ⟨⟨e, e⟩, e, ⟨e, e⟩⟩⟩

def product (s t : Certified) (k : ℕ) : B := dot s t k

def variation (x y dx dy : Certified) (k : ℕ) : B :=
  mul 2 (add (product x dx k) (product y dy k))

def extend (full : Bool) (r : Rows) (a : Derived) (k : ℕ) : Derived :=
  let x := r.q.r0
  let y := r.q.r1
  let xx := product x x k
  let yy := product y y k
  ⟨⟨push a.sq.p0 xx, push a.sq.p1 yy⟩,
   push a.stiff (add (add xx yy) (if k = 0 then betaBall else 0)),
   if full then
     ⟨push a.delta.p0 (variation x y r.q.r2 r.q.r3 k),
      push a.delta.p1 (variation x y r.q.r4 r.q.r5 k)⟩
   else a.delta⟩

/-- The common stiffness and its two variations have already been extended
through degree `k` before this function is applied. -/
def acceleration (q : Eight Certified) (a : Derived) (k : ℕ) : Eight B :=
  let f := -(hBall 0 * hBall 0)
  let g := -(hBall 1 * hBall 1)
  let baseTerm := fun x => product a.stiff x k
  let coupled := fun dx dc x => add (baseTerm dx) (product dc x k)
  ⟨mul f (baseTerm q.r0), mul g (baseTerm q.r1),
   mul f (coupled q.r2 a.delta.p0 q.r0), mul g (coupled q.r3 a.delta.p0 q.r1),
   mul f (coupled q.r4 a.delta.p1 q.r0), mul g (coupled q.r5 a.delta.p1 q.r1),
   mul f (baseTerm q.r6), mul g (baseTerm q.r7)⟩

def update (dt : B) (full : Bool) (r : Rows) (a : Derived) (k : ℕ) : Rows :=
  let dt₂ := mul dt dt
  let u := acceleration r.q a k
  let den := Nat.mul (Nat.add k 1) (Nat.add k 2)
  let pos := fun q z => push q (divNat (mul dt₂ z) den)
  let vel := fun d z => add d (divNat (mul dt z) (Nat.add k 1))
  let q := r.q
  let d := r.d
  let x := pos q.r0 u.r0
  let y := pos q.r1 u.r1
  let p := vel d.r0 u.r0
  let v := vel d.r1 u.r1
  if full then
    ⟨⟨x, y, pos q.r2 u.r2, pos q.r3 u.r3, pos q.r4 u.r4, pos q.r5 u.r5,
        pos q.r6 u.r6, pos q.r7 u.r7⟩,
     ⟨p, v, vel d.r2 u.r2, vel d.r3 u.r3, vel d.r4 u.r4, vel d.r5 u.r5,
        vel d.r6 u.r6, vel d.r7 u.r7⟩,
     ⟨vel r.integ.p0 (product a.stiff a.sq.p0 k), vel r.integ.p1 (product a.stiff a.sq.p1 k)⟩⟩
  else
    ⟨⟨x, y, q.r2, q.r3, q.r4, q.r5, q.r6, q.r7⟩,
     ⟨p, v, d.r2, d.r3, d.r4, d.r5, d.r6, d.r7⟩, r.integ⟩

def sweep (dt : B) (full : Bool) (k : ℕ) (v : Table) : Table :=
  let a := extend full v.rows v.aux k
  ⟨update dt full v.rows a k, a⟩

def build (u : State B) (dt : B) (full : Bool) : ℕ → Table :=
  Nat.rec (init u dt) (sweep dt full)

def read (r : Rows) (n : ℕ) : State B where
  q i := scheme.sum (r.q.get i) (n + 1)
  d := r.d.get
  integ := r.integ.get

def polynomial (u : State B) (dt : B) (full : Bool) (n : ℕ) : State B :=
  read (build u dt full n).rows n

def advance (u : State B) (dt : B) (full : Bool := true) : State B :=
  (polynomial u dt full 42).inflate (tail (mass u full))

end

end Kirchhoff.Certificate.KernelTaylor
