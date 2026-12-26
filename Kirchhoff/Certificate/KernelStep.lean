module

public import Kirchhoff.Certificate.KernelScheme
public import Kirchhoff.Certificate.Advance

@[expose] public section

/-!
# Equality of the fixed-column and indexed recurrences

The eight position and velocity columns are compared entry by entry before
the induction over the degree. This avoids any reduction on numerical
witnesses. The result applies at arbitrary order, in both the point and the
full-box calculation, without bounds on the input balls.
-/

namespace Kirchhoff.Certificate.KernelTaylor

open Packed (Certified)
open Taylor (State Scheme)
noncomputable section

private def packRows (r : Rows) : Taylor.Rows Certified :=
  ⟨Vector.ofFn r.q.get, Vector.ofFn r.d.get, Vector.ofFn r.integ.get⟩

private def packDerived (v : Derived) : Taylor.Derived Certified :=
  ⟨Vector.ofFn v.sq.get, v.stiff, Vector.ofFn v.delta.get⟩

private def packTable (t : Table) : Taylor.Table Certified :=
  ⟨packRows t.rows, packDerived t.aux⟩

private theorem eqVec {α : Type} {n : ℕ} {x y : Vector α n}
    (h : ∀ j : Fin n, x[j.val] = y[j.val]) : x = y := by
  apply Vector.ext
  intro i hi
  exact h ⟨i, hi⟩

private theorem eqRows {x y : Taylor.Rows Certified}
    (hq : ∀ i : Fin 8, x.q[i.val] = y.q[i.val])
    (hd : ∀ i : Fin 8, x.d[i.val] = y.d[i.val])
    (hi : ∀ j : Fin 2, x.integ[j.val] = y.integ[j.val]) : x = y := by
  have hq' := eqVec hq
  have hd' := eqVec hd
  have hi' := eqVec hi
  cases x; cases y
  congr

private theorem eqDerived {x y : Taylor.Derived Certified}
    (hsq : ∀ i : Fin 2, x.sq[i.val] = y.sq[i.val])
    (hc : x.stiff = y.stiff)
    (hd : ∀ i : Fin 2, x.delta[i.val] = y.delta[i.val]) : x = y := by
  have hsq' := eqVec hsq
  have hd' := eqVec hd
  cases x; cases y
  congr

private theorem pack_init (u : State B) (dt : B) :
    packTable (init u dt) = scheme.init u dt := by
  unfold packTable Scheme.init
  congr 1
  · apply eqRows <;> intro i <;>
      simp only [packRows, init, mul_eq, Vector.getElem_ofFn] <;>
      fin_cases i <;> rfl

private theorem pack_extend (full : Bool) (r : Rows) (a : Derived) (k : ℕ) :
    packDerived (extend full r a k) =
      scheme.extend full (packRows r) (packDerived a) k := by
  apply eqDerived
  · intro i
    simp only [packDerived, extend, Scheme.extend, packRows, Vector.getElem_ofFn]
    fin_cases i <;> rfl
  · simp only [packDerived, extend, Scheme.extend, packRows, Vector.getElem_ofFn, add_eq]
    rfl
  · intro j
    cases full <;> simp only [packDerived, extend, Scheme.extend, packRows, Vector.getElem_ofFn,
      Bool.false_eq_true, ite_false, ite_true, variation, add_eq, mul_eq]
    fin_cases j <;> rfl

private theorem acceleration_eq (r : Rows) (a : Derived) (k : ℕ) (i : Fin 8) :
    (acceleration r.q a k).get i =
      scheme.acceleration (packRows r) (packDerived a) i k := by
  simp only [acceleration, add_eq, mul_eq]
  fin_cases i <;> rfl

private theorem update_q (dt : B) (full : Bool) (r : Rows) (a : Derived) (k : ℕ) (i : Fin 8) :
    (update dt full r a k).q.get i =
      if Taylor.active full i then
        push (r.q.get i) (divNat (mul (mul dt dt) ((acceleration r.q a k).get i)) ((k+1)*(k+2)))
      else r.q.get i := by
  cases full <;> fin_cases i <;> rfl

private theorem update_d (dt : B) (full : Bool) (r : Rows) (a : Derived) (k : ℕ) (i : Fin 8) :
    (update dt full r a k).d.get i =
      if Taylor.active full i then
        add (r.d.get i) (divNat (mul dt ((acceleration r.q a k).get i)) (k+1))
      else r.d.get i := by
  cases full <;> fin_cases i <;> rfl

private theorem update_integ (dt : B) (full : Bool) (r : Rows) (a : Derived) (k : ℕ) (j : Fin 2) :
    (update dt full r a k).integ.get j =
      if full then add (r.integ.get j) (divNat (mul dt (product a.stiff (a.sq.get j) k)) (k+1))
      else r.integ.get j := by
  cases full <;> fin_cases j <;> rfl

private theorem pack_update (dt : B) (full : Bool) (r : Rows) (a : Derived) (k : ℕ) :
    packRows (update dt full r a k) =
      scheme.update dt full (packRows r) (packDerived a) k := by
  apply eqRows
  · intro i
    simp only [Scheme.update, ← acceleration_eq]
    simp only [packRows, Vector.getElem_ofFn, update_q, divNat_eq, mul_eq]
    split <;> rfl
  · intro i
    simp only [Scheme.update, ← acceleration_eq]
    simp only [packRows, Vector.getElem_ofFn, update_d, add_eq, divNat_eq, mul_eq]
    split <;> rfl
  · intro j
    cases full <;>
      simp only [Scheme.update, packRows, packDerived, Vector.getElem_ofFn,
        update_integ, add_eq, divNat_eq, mul_eq, Bool.false_eq_true, ite_false, ite_true]
    rfl

private theorem pack_sweep (dt : B) (full : Bool) (k : ℕ) (v : Table) :
    packTable (sweep dt full k v) = scheme.sweep dt full k (packTable v) := by
  simp only [sweep, Scheme.sweep, packTable, pack_update, pack_extend]

private theorem pack_build (u : State B) (dt : B) (full : Bool) (n : ℕ) :
    packTable (build u dt full n) = scheme.build u dt full n := by
  induction n with
  | zero => exact pack_init _ _
  | succ n ih =>
    change packTable (sweep dt full n (build u dt full n)) =
      scheme.sweep dt full n (scheme.build u dt full n)
    rw [pack_sweep, ih]

/-- Equality includes all eight physical derivatives, both accumulated
integrals and every position, even on the inactive rows of a center run. -/
theorem polynomial_eq (u : State B) (dt : B) (full : Bool) (n : ℕ) :
    polynomial u dt full n = scheme.polynomial u dt full n := by
  rw [polynomial, Scheme.polynomial, ← pack_build]
  simp only [read, Scheme.read, packTable, packRows, Vector.getElem_ofFn]

theorem polynomial_eq_reference (u : State B) (dt : B) (full : Bool) (n : ℕ) :
    polynomial u dt full n = Taylor.polynomial u dt full n :=
  (polynomial_eq u dt full n).trans (scheme_sound.polynomial_eq_reference u dt full n)

theorem advance_eq (u : State B) (dt : B) (full : Bool) :
    advance u dt full = Taylor.advance u dt full := by
  rw [advance, polynomial_eq_reference]
  rfl

/-- The unrolled calculation encloses the real solution, including a signed
correction step and both accumulated quadratures. -/
theorem mem_advance {q : Fin 8 → ℝ → ℝ} {full : Bool} {t H : ℝ} {u : Taylor.State B} {dt : B}
    (e : Taylor.Equations q full) (he : EventBox.energy (Taylor.state q 0) = 1001/2000)
    (hu : u.Mem (Taylor.state q t) full) (hd : dt.Mem H) (hsize : 64 * dt.size ≤ unit) :
    (KernelTaylor.advance u dt full).Mem (Taylor.state q (t + H)) full := by
  rw [KernelTaylor.advance_eq]
  exact Taylor.mem_advance e he hu hd hsize

end
end Kirchhoff.Certificate.KernelTaylor
