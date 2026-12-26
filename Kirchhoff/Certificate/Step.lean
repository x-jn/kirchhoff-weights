module

public import Kirchhoff.Certificate.Convolution
public import Kirchhoff.Certificate.Remainder
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The real Taylor step

The rows of the state are ordered as in the second integration. Rows 0 and 1
are the two base positions, rows 2–5 are the two frame variations, rows 6
and 7 are passive. The derivatives are physical derivatives throughout.
Taylor coefficients include the signed power of the actual step length.
-/

namespace Kirchhoff.Certificate.Taylor

/-- Values at one point, in either exact real or fixed-point arithmetic. -/
structure State (α : Type) where
  q : Fin 8 → α
  d : Fin 8 → α
  integ : Fin 2 → α

/-- The point calculation needs only the first two rows. -/
def active (full : Bool) (i : Fin 8) : Prop := full = true ∨ i.val < 2

instance (full : Bool) (i : Fin 8) : Decidable (active full i) := by
  unfold active
  infer_instance

structure State.Mem (u : State B) (a : State ℝ) (full : Bool := true) : Prop where
  q : ∀ i : Fin 8, active full i → (u.q i).Mem (a.q i)
  d : ∀ i : Fin 8, active full i → (u.d i).Mem (a.d i)
  integ : full = true → ∀ i : Fin 2, (u.integ i).Mem (a.integ i)

def betaBall : B := (1 : B).divNat 2000

def gBall : B := (B.ofInt 18).divNat 5

def hBall (i : Fin 2) : B := if i = 0 then 1 else gBall

noncomputable def h (i : Fin 2) : ℝ := if i = 0 then 1 else 18 / 5

/-- Column-free index in the base pair. -/
def base (i : Fin 2) : Fin 8 := ⟨i.val, by omega⟩

def row (i : Fin 8) : Fin 2 := ⟨i.val % 2, by omega⟩

def left (j : Fin 2) : Fin 8 := ⟨2 + 2 * j.val, by omega⟩

def right (j : Fin 2) : Fin 8 := ⟨3 + 2 * j.val, by omega⟩

def column (i : Fin 8) : Fin 2 := if i.val < 4 then 0 else 1

def width (u : State B) (i : Fin 8) : ℤ := max (u.q i).size (u.d i).size

/-- The integer majorant is recomputed before every individual step. -/
def mass (u : State B) (full : Bool) : ℤ :=
  if full then
    max unit (max (max (width u 2) (width u 3))
      (max (max (width u 4) (width u 5)) (max (width u 6) (width u 7))))
  else unit

theorem mem_betaBall : betaBall.Mem (1 / 2000) := by
  simpa only [betaBall, Nat.cast_ofNat] using B.mem_one.divNat (k := 2000) (by decide)

theorem mem_gBall : gBall.Mem (18 / 5) := by
  simpa only [gBall, Nat.cast_ofNat, Int.cast_ofNat] using
    (B.mem_ofInt 18).divNat (k := 5) (by decide)

theorem mem_hBall (i : Fin 2) : (hBall i).Mem (h i) := by
  unfold hBall h
  split
  · exact B.mem_one
  · exact mem_gBall

theorem unit_le_mass (u : State B) (full : Bool) : unit ≤ mass u full := by
  unfold mass
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem width_le_mass (u : State B) (i : Fin 8) (hi : 2 ≤ i.val) :
    width u i ≤ mass u true := by
  fin_cases i <;> simp [mass, le_max_iff] at *

/-- Spatial part of the acceleration, including both parts of the
differentiated product for the frame rows. -/
noncomputable def acc (Q : Fin 8 → ℕ → ℝ) (i : Fin 8) (k : ℕ) : ℝ :=
  let C := stiffJet (1 / 2000) (Q 0) (Q 1)
  let DC := varJet (Q 0) (Q 1) (Q (left (column i))) (Q (right (column i)))
  let force := conv C (Q i) k
  (-(h (row i) * h (row i))) *
    if 2 ≤ i.val ∧ i.val < 6 then force + conv DC (Q (base (row i))) k else force

noncomputable def integrand (Q : Fin 8 → ℕ → ℝ) (i : Fin 2) (k : ℕ) : ℝ :=
  conv (stiffJet (1 / 2000) (Q 0) (Q 1)) (conv (Q (base i)) (Q (base i))) k


/-- The recurrence for real coefficients scaled by the signed length H.
A and I are the jets of the acceleration and of the primitive's derivative.
No lower bound on the step length is needed. -/
structure Recurrence (full : Bool) (a : State ℝ) (H : ℝ)
    (Q A : Fin 8 → ℕ → ℝ) (I : Fin 2 → ℕ → ℝ) : Prop where
  zero : ∀ i, active full i → Q i 0 = a.q i
  one : ∀ i, active full i → Q i 1 = H * a.d i
  next : ∀ i, active full i → ∀ k : ℕ,
    Q i (k+2) = H ^ 2 * A i k / (((k : ℝ) + 1) * (k + 2))
  accel : ∀ i, active full i → ∀ k, A i k = acc Q i k
  integrals : full = true → ∀ i k, I i k = integrand Q i k

noncomputable def realPolynomial (a : State ℝ) (H : ℝ)
    (Q A : Fin 8 → ℕ → ℝ) (I : Fin 2 → ℕ → ℝ) (n : ℕ) : State ℝ where
  q i := ∑ k ∈ Finset.range (n + 1), Q i k
  d i := a.d i + ∑ k ∈ Finset.range n, H * A i k / ((k : ℝ) + 1)
  integ i := a.integ i + ∑ k ∈ Finset.range n, H * I i k / ((k : ℝ) + 1)

/-- One uniform error allowance for all signed Taylor remainders. -/
def State.inflate (a : State B) (e : ℤ) : State B where
  q i := (a.q i).inflate e
  d i := (a.d i).inflate e
  integ i := (a.integ i).inflate e


/-- Arithmetic on finite coefficient histories. The concrete state only
stores the columns and the current partial sums. -/
structure Scheme (σ : Type) where
  empty : σ
  push : σ → B → σ
  dot : σ → σ → ℕ → B
  square : σ → ℕ → B
  sum : σ → ℕ → B

def atD (x : Array B) (k : ℕ) : B := x[k]?.getD 0

/-- A change of representation must agree on every coefficient used,
including orders beyond the length of the current prefix. -/
structure Scheme.Sound {σ : Type} (s : Scheme σ) (arr : σ → Array B) : Prop where
  empty : arr s.empty = #[]
  push : ∀ x c, arr (s.push x c) = (arr x).push c
  dot : ∀ x y k, s.dot x y k = B.dot (atD (arr x)) (atD (arr y)) k
  square : ∀ x k, s.square x k = B.dot (atD (arr x)) (atD (arr x)) k
  sum : ∀ x n, s.sum x n = B.sum (atD (arr x)) n

def reference : Scheme (Array B) where
  empty := #[]
  push x c := x.push c
  dot x y := B.dot (atD x) (atD y)
  square x := B.dotSelf (atD x)
  sum x := B.sum (atD x)

theorem reference_sound : reference.Sound id :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun x k => B.dotSelf_eq_dot (atD x) k,
    fun _ _ => rfl⟩


open scoped ContDiff

/-! ### The real equations and their jets -/

noncomputable def c (q : Fin 8 → ℝ → ℝ) (t : ℝ) : ℝ :=
  q 0 t * q 0 t + q 1 t * q 1 t + 1 / 2000

noncomputable def density (q : Fin 8 → ℝ → ℝ) (j : Fin 2) (t : ℝ) : ℝ :=
  c q t * (q (base j) t * q (base j) t)

/-- The accumulated primitive is based at the original section. -/
noncomputable def state (q : Fin 8 → ℝ → ℝ) (t : ℝ) : State ℝ where
  q i := q i t
  d i := deriv (q i) t
  integ j := ∫ x in (0 : ℝ)..t, density q j x

noncomputable def rhs (q : Fin 8 → ℝ → ℝ) (i : Fin 8) (t : ℝ) : ℝ :=
  let dc := 2 * (q 0 t * q (left (column i)) t + q 1 t * q (right (column i)) t)
  (-(h (row i) * h (row i))) *
    if 2 ≤ i.val ∧ i.val < 6 then c q t * q i t + dc * q (base (row i)) t
    else c q t * q i t

structure Equations (q : Fin 8 → ℝ → ℝ) (full : Bool) : Prop where
  smooth : ∀ i, active full i → ContDiff ℝ ∞ (q i)
  eqn : ∀ i, active full i → ∀ t, HasDerivAt (deriv (q i)) (rhs q i t) t

theorem active_base (full : Bool) (i : Fin 2) : active full (base i) :=
  Or.inr i.isLt

theorem active_zero (full : Bool) : active full 0 := Or.inr (by decide)
theorem active_one (full : Bool) : active full 1 := Or.inr (by decide)


theorem Equations.recurrence {q : Fin 8 → ℝ → ℝ} {full : Bool}
    (e : Equations q full) (t H : ℝ) :
    Recurrence full (state q t) H (fun i => jet H t (q i))
      (fun i => jet H t (deriv (deriv (q i)))) (fun j => jet H t (density q j)) := by
  have hx := e.smooth 0 (active_zero full)
  have hy := e.smooth 1 (active_one full)
  refine ⟨fun i _ => jet_zero _ _ _, fun i _ => jet_one _ _ _,
    fun i _ k => jet_succ_succ _ _ _ k, ?_, ?_⟩
  · intro i hi k
    have he := e.eqn i hi
    dsimp only [acc]
    by_cases hz : 2 ≤ i.val ∧ i.val < 6
    · have hf : full = true := hi.resolve_right (not_lt.mpr hz.1)
      simp only [rhs, ite_eq_left hz] at he ⊢
      exact jet_variation_acceleration H t (1/2000) (h (row i)) hx hy
        (e.smooth _ (Or.inl hf)) (e.smooth _ (Or.inl hf))
        (e.smooth _ (active_base full _)) (e.smooth i hi) he k
    · simp only [rhs, ite_eq_right hz] at he ⊢
      exact jet_base_acceleration H t (1/2000) (h (row i)) hx hy (e.smooth i hi) he k
  · intro _ j k
    exact jet_integrand H t (1/2000) hx hy (e.smooth _ (active_base full j)) k


/-! ### Finite Taylor sweeps

The histories of the positions start with two entries. A sweep first appends
one coefficient of each square, of the stiffness and of each varied stiffness.
It then appends the next position coefficient and updates both partial sums.
The last position coefficient is needed only as a convenient uniform invariant
and is omitted from the final sum. -/

structure Rows (σ : Type) where
  q : Vector σ 8
  d : Vector B 8
  integ : Vector B 2

structure Derived (σ : Type) where
  sq : Vector σ 2
  stiff : σ
  delta : Vector σ 2

structure Table (σ : Type) where
  rows : Rows σ
  aux : Derived σ

namespace Scheme
variable {σ : Type} (s : Scheme σ)

def init (u : State B) (dt : B) : Table σ :=
  ⟨⟨Vector.ofFn fun i => s.push (s.push s.empty (u.q i)) (dt * u.d i),
    Vector.ofFn u.d, Vector.ofFn u.integ⟩,
    ⟨Vector.replicate 2 s.empty, s.empty, Vector.replicate 2 s.empty⟩⟩

def variation (r : Rows σ) (j : Fin 2) (k : ℕ) : B :=
  (2 : B) * (s.dot r.q[0] r.q[(left j).val] k + s.dot r.q[1] r.q[(right j).val] k)

def extend (full : Bool) (r : Rows σ) (a : Derived σ) (k : ℕ) : Derived σ :=
  let sq : Vector B 2 := Vector.ofFn fun i => s.square r.q[(base i).val] k
  ⟨Vector.ofFn fun i => s.push a.sq[i.val] sq[i.val],
   s.push a.stiff (sq[0] + sq[1] + if k = 0 then betaBall else 0),
   if full then Vector.ofFn fun i => s.push a.delta[i.val] (s.variation r i k)
   else a.delta⟩


def acceleration (r : Rows σ) (a : Derived σ) (i : Fin 8) (k : ℕ) : B :=
  let z := s.dot a.stiff r.q[i.val] k
  let w := hBall (row i)
  (-(w * w)) *
    if 2 ≤ i.val ∧ i.val < 6 then
      z + s.dot a.delta[(column i).val] r.q[(base (row i)).val] k
    else z

def update (dt : B) (full : Bool) (r : Rows σ) (a : Derived σ) (k : ℕ) : Rows σ :=
  let dt₂ := dt * dt
  let accs : Vector B 8 := Vector.ofFn fun i =>
    if active full i then s.acceleration r a i k else 0
  ⟨Vector.ofFn fun i =>
      if active full i then
        s.push r.q[i.val] ((dt₂ * accs[i.val]).divNat ((k+1)*(k+2)))
      else r.q[i.val],
    Vector.ofFn fun i =>
      if active full i then r.d[i.val] + (dt * accs[i.val]).divNat (k+1)
      else r.d[i.val],
    if full then Vector.ofFn fun i =>
      r.integ[i.val] + (dt * s.dot a.stiff a.sq[i.val] k).divNat (k+1)
    else r.integ⟩

def sweep (dt : B) (full : Bool) (k : ℕ) (v : Table σ) : Table σ :=
  let a := s.extend full v.rows v.aux k
  ⟨s.update dt full v.rows a k, a⟩

def build (u : State B) (dt : B) (full : Bool) : ℕ → Table σ :=
  Nat.rec (s.init u dt) (s.sweep dt full)

def read (r : Rows σ) (n : ℕ) : State B where
  q i := s.sum r.q[i.val] (n + 1)
  d i := r.d[i.val]
  integ i := r.integ[i.val]

def polynomial (u : State B) (dt : B) (full : Bool) (n : ℕ) : State B :=
  s.read (s.build u dt full n).rows n

def advance (u : State B) (dt : B) (full : Bool := true) : State B :=
  (s.polynomial u dt full 42).inflate (tail (mass u full))

end Scheme

def polynomial (u : State B) (dt : B) (full : Bool) (n : ℕ) : State B :=
  reference.polynomial u dt full n

def advance (u : State B) (dt : B) (full : Bool := true) : State B :=
  reference.advance u dt full


/-! ### Enclosure invariants for prefixes of arbitrary length -/

section Invariants

variable {σ : Type} {s : Scheme σ} {arr : σ → Array B}
variable {full : Bool} {a : State ℝ} {H : ℝ} {Q A : Fin 8 → ℕ → ℝ} {I : Fin 2 → ℕ → ℝ}
variable {u : State B} {dt : B} {n : ℕ}

structure Covers (arr : σ → Array B) (v : σ) (x : ℕ → ℝ) (n : ℕ) : Prop where
  size : (arr v).size = n
  mem : ∀ j < n, (atD (arr v) j).Mem (x j)

theorem Scheme.Sound.covers_empty (hs : s.Sound arr) (x : ℕ → ℝ) :
    Covers arr s.empty x 0 :=
  ⟨by rw [hs.empty]; rfl, fun _ hj => by omega⟩

theorem Covers.push {v : σ} {x : ℕ → ℝ} {c : B}
    (hv : Covers arr v x n) (hs : s.Sound arr) (hc : c.Mem (x n)) :
    Covers arr (s.push v c) x (n + 1) := by
  constructor
  · rw [hs.push, Array.size_push, hv.size]
  · intro j hj
    rw [hs.push, atD, Array.getElem?_push, hv.size]
    split
    · subst j
      exact hc
    · exact hv.mem j (by omega)


theorem Covers.dot {v w : σ} {x y : ℕ → ℝ} {m k : ℕ}
    (hv : Covers arr v x n) (hw : Covers arr w y m) (hs : s.Sound arr)
    (hk : k < n) (hk' : k < m) :
    (s.dot v w k).Mem (conv x y k) := by
  rw [hs.dot]
  exact B.mem_dot (fun _ hi => hv.mem _ (lt_of_le_of_lt hi hk))
    (fun _ hi => hw.mem _ (lt_of_le_of_lt hi hk'))

theorem Covers.square {v : σ} {x : ℕ → ℝ} {k : ℕ}
    (hv : Covers arr v x n) (hs : s.Sound arr) (hk : k < n) :
    (s.square v k).Mem (conv x x k) := by
  rw [hs.square, ← hs.dot]
  exact hv.dot hv hs hk hk

theorem Covers.sum {v : σ} {x : ℕ → ℝ} {k : ℕ}
    (hv : Covers arr v x n) (hs : s.Sound arr) (hk : k ≤ n) :
    (s.sum v k).Mem (∑ i ∈ Finset.range k, x i) := by
  rw [hs.sum]
  exact B.mem_sum fun _ hi => hv.mem _ (lt_of_lt_of_le hi hk)


/-- After n sweeps each position has coefficients through n+1, while
velocities and primitives have been summed through degree n. -/
structure Rows.Valid (arr : σ → Array B) (r : Rows σ) (full : Bool) (a : State ℝ) (H : ℝ)
    (Q A : Fin 8 → ℕ → ℝ) (I : Fin 2 → ℕ → ℝ) (n : ℕ) : Prop where
  q : ∀ i, active full i → Covers arr r.q[i.val] (Q i) (n + 2)
  d : ∀ i, active full i → r.d[i.val].Mem ((realPolynomial a H Q A I n).d i)
  integ : full = true → ∀ i : Fin 2, r.integ[i.val].Mem ((realPolynomial a H Q A I n).integ i)

structure Derived.Valid (arr : σ → Array B) (v : Derived σ)
    (full : Bool) (Q : Fin 8 → ℕ → ℝ) (n : ℕ) : Prop where
  sq : ∀ j : Fin 2, Covers arr v.sq[j.val] (conv (Q (base j)) (Q (base j))) n
  stiff : Covers arr v.stiff (stiffJet (1 / 2000) (Q 0) (Q 1)) n
  delta : full = true → ∀ j : Fin 2, Covers arr v.delta[j.val]
    (varJet (Q 0) (Q 1) (Q (left j)) (Q (right j))) n

structure Table.Valid (arr : σ → Array B) (v : Table σ) (full : Bool) (a : State ℝ) (H : ℝ)
    (Q A : Fin 8 → ℕ → ℝ) (I : Fin 2 → ℕ → ℝ) (n : ℕ) : Prop where
  rows : v.rows.Valid arr full a H Q A I n
  aux : v.aux.Valid arr full Q n


theorem Scheme.Sound.init_valid (hs : s.Sound arr) (hu : u.Mem a full) (hd : dt.Mem H)
    (hr : Recurrence full a H Q A I) :
    (s.init u dt).Valid arr full a H Q A I 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i hi
    simp only [Scheme.init, Vector.getElem_ofFn]
    apply Covers.push _ hs
    · rw [hr.one i hi]
      exact hd.mul (hu.d i hi)
    · apply (hs.covers_empty _).push hs
      rw [hr.zero i hi]
      exact hu.q i hi
  · intro i hi
    simpa [Scheme.init, realPolynomial] using hu.d i hi
  · intro hf i
    simpa [Scheme.init, realPolynomial] using hu.integ hf i
  · intro i
    simp only [Scheme.init, Vector.getElem_replicate]
    exact hs.covers_empty _
  · exact hs.covers_empty _
  · intro _ j
    simp only [Scheme.init, Vector.getElem_replicate]
    exact hs.covers_empty _

variable {r : Rows σ} {v : Derived σ}

theorem Rows.Valid.mem_variation (hr : r.Valid arr full a H Q A I n) (hs : s.Sound arr)
    (hf : full = true) (j : Fin 2) :
    (s.variation r j n).Mem (varJet (Q 0) (Q 1) (Q (left j)) (Q (right j)) n) := by
  have h₂ : (2 : B).Mem (2 : ℝ) := by
    change (B.ofInt 2).Mem (2 : ℝ)
    simpa only [Int.cast_ofNat] using B.mem_ofInt 2
  have hlt : n < n + 2 := by omega
  exact h₂.mul (((hr.q 0 (active_zero _)).dot (hr.q (left j) (.inl hf)) hs hlt hlt).add
    ((hr.q 1 (active_one _)).dot (hr.q (right j) (.inl hf)) hs hlt hlt))


theorem Derived.Valid.extend (hv : v.Valid arr full Q n) (hs : s.Sound arr)
    (hr : r.Valid arr full a H Q A I n) :
    (s.extend full r v n).Valid arr full Q (n+1) := by
  have hlt : n < n + 2 := by omega
  have hsquare (j : Fin 2) :=
    (hr.q _ (active_base full j)).square hs hlt
  constructor
  · intro j
    simp only [Scheme.extend, Vector.getElem_ofFn]
    exact (hv.sq j).push hs (hsquare j)
  · simp only [Scheme.extend, Vector.getElem_ofFn]
    apply hv.stiff.push hs
    unfold stiffJet
    have hconst : (if n = 0 then betaBall else 0).Mem
        (if n = 0 then 1 / 2000 else 0) := by
      split
      · exact mem_betaBall
      · exact B.mem_zero
    exact ((hsquare 0).add (hsquare 1)).add hconst
  · intro hf j
    simp only [Scheme.extend, ite_eq_left hf, Vector.getElem_ofFn]
    exact (hv.delta hf j).push hs (hr.mem_variation hs hf j)

theorem Rows.Valid.mem_acceleration (hr : r.Valid arr full a H Q A I n)
    (hs : s.Sound arr) (hv : v.Valid arr full Q (n+1))
    (he : Recurrence full a H Q A I) (i : Fin 8) (hi : active full i) :
    (s.acceleration r v i n).Mem (A i n) := by
  have h1 : n < n + 1 := Nat.lt_succ_self _
  have h2 : n < n + 2 := by omega
  have hforce := hv.stiff.dot (hr.q i hi) hs h1 h2
  rw [he.accel i hi]
  dsimp only [Scheme.acceleration, acc]
  have hh := mem_hBall (row i)
  apply (hh.mul hh).neg.mul
  split
  · next hvar =>
    have hf := hi.resolve_right (not_lt.mpr hvar.1)
    exact hforce.add ((hv.delta hf _).dot (hr.q _ (active_base full _)) hs h1 h2)
  · exact hforce


theorem Rows.Valid.update (hr : r.Valid arr full a H Q A I n) (hs : s.Sound arr)
    (hv : v.Valid arr full Q (n+1)) (hd : dt.Mem H) (he : Recurrence full a H Q A I) :
    (s.update dt full r v n).Valid arr full a H Q A I (n+1) := by
  have hacc := hr.mem_acceleration hs hv he
  constructor
  · intro i hi
    simp only [Scheme.update, Vector.getElem_ofFn, ite_eq_left hi]
    apply (hr.q i hi).push hs
    rw [he.next i hi n]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_two] using
      ((hd.mul hd).mul (hacc i hi)).divNat (k := (n+1)*(n+2)) (Nat.mul_pos (by omega) (by omega))
  · intro i hi
    simp only [Scheme.update, Vector.getElem_ofFn, ite_eq_left hi, realPolynomial,
      Finset.sum_range_succ, ← add_assoc]
    apply (hr.d i hi).add
    simpa only [Nat.cast_add, Nat.cast_one] using
      (hd.mul (hacc i hi)).divNat (k := n+1) (by omega)
  · intro hf j
    simp only [Scheme.update, ite_eq_left hf, Vector.getElem_ofFn, realPolynomial,
      Finset.sum_range_succ, ← add_assoc]
    apply (hr.integ hf j).add
    rw [he.integrals hf j n]
    have h1 : n < n+1 := Nat.lt_succ_self _
    have hdot := hv.stiff.dot (hv.sq j) hs h1 h1
    simpa only [Nat.cast_add, Nat.cast_one, integrand] using
      (hd.mul hdot).divNat (k := n+1) (by omega)


/-- Induction over the degree, simultaneously for all columns. -/
theorem Scheme.Sound.build_valid (hs : s.Sound arr) (hu : u.Mem a full) (hd : dt.Mem H)
    (hr : Recurrence full a H Q A I) (n : ℕ) :
    (s.build u dt full n).Valid arr full a H Q A I n := by
  induction n with
  | zero => exact hs.init_valid hu hd hr
  | succ n ih =>
    have hv := ih.aux.extend hs ih.rows
    exact ⟨ih.rows.update hs hv hd hr, hv⟩

/-- The finite calculation encloses the real polynomial, at every degree.
This statement has no small-step hypothesis. Only the later remainder
estimate requires the displacement to have magnitude at most 1/64. -/
theorem Scheme.Sound.mem_polynomial (hs : s.Sound arr) (hu : u.Mem a full) (hd : dt.Mem H)
    (hr : Recurrence full a H Q A I) (n : ℕ) :
    (s.polynomial u dt full n).Mem (realPolynomial a H Q A I n) full := by
  have hv := (hs.build_valid hu hd hr n).rows
  exact ⟨fun i hi => (hv.q i hi).sum hs (Nat.le_succ (n+1)), hv.d, hv.integ⟩

theorem mem_polynomial (hu : u.Mem a full) (hd : dt.Mem H)
    (hr : Recurrence full a H Q A I) (n : ℕ) :
    (polynomial u dt full n).Mem (realPolynomial a H Q A I n) full :=
  reference_sound.mem_polynomial hu hd hr n

end Invariants
end Kirchhoff.Certificate.Taylor
