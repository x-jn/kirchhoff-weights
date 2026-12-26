module

public import Kirchhoff.Certificate.EventBox
public import Kirchhoff.Certificate.Majorant

@[expose] public section

/-!
# Enclosing the real flow by a Taylor step

Energy controls the two base rows. The six auxiliary positions and their
physical velocities can grow, so the radius used for a step is computed
anew from the incoming balls. The accumulated integrals always start at
the original section.
-/

namespace Kirchhoff.Certificate.Taylor

open Set
open scoped ContDiff

variable {q : Fin 8 → ℝ → ℝ} {full : Bool} {t s H : ℝ} {u : State B} {dt : B}

theorem Equations.toBase (e : Equations q true) : Equations q false :=
  ⟨fun i _ => e.smooth i (Or.inl rfl), fun i _ => e.eqn i (Or.inl rfl)⟩

theorem Equations.contDiff_density (e : Equations q full) (j : Fin 2) :
    ContDiff ℝ ∞ (density q j) := by
  have hx := e.smooth 0 (active_zero full)
  have hy := e.smooth 1 (active_one full)
  have hw := e.smooth _ (active_base full j)
  exact (((hx.mul hx).add (hy.mul hy)).add contDiff_const).mul (hw.mul hw)

theorem Equations.hasDerivAt_q (e : Equations q full) (i : Fin 8) (hi : active full i) (s : ℝ) :
    HasDerivAt (q i) (deriv (q i) s) s :=
  ((e.smooth i hi).differentiable (by simp) s).hasDerivAt

theorem Equations.low (e : Equations q full) (s : ℝ) :
    HasDerivAt (deriv (q 0)) (-(1 * 1) * (c q s * q 0 s)) s :=
  e.eqn 0 (active_zero full) s

theorem Equations.high (e : Equations q full) (s : ℝ) :
    HasDerivAt (deriv (q 1)) (-((18/5) * (18/5)) * (c q s * q 1 s)) s :=
  e.eqn 1 (active_one full) s

theorem Equations.dp (e : Equations q full) (s : ℝ) :
    HasDerivAt (deriv (q 0)) (-EventBox.stiff (state q s) * q 0 s) s := by
  apply (e.low s).congr_deriv
  simp only [EventBox.stiff, state, c]
  ring

theorem Equations.dq (e : Equations q full) (s : ℝ) :
    HasDerivAt (deriv (q 1)) (-((18/5)^2) * EventBox.stiff (state q s) * q 1 s) s := by
  apply (e.high s).congr_deriv
  simp only [EventBox.stiff, state, c]
  ring

/-- Conservation along the entire exact trajectory, without section assumptions. -/
theorem Equations.energy (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (s : ℝ) : EventBox.energy (state q s) = 1001/2000 :=
  FirstReturn.energy_conserved (x := q 0) (y := q 1) (p := deriv (q 0)) (q := deriv (q 1))
    (e.hasDerivAt_q _ (active_zero full)) (e.hasDerivAt_q _ (active_one full)) e.dp e.dq hE s

/-- Connect the same orbit used by the integrator to the event bracket. -/
theorem Equations.baseOrbit (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hx : 0 < q 0 0) (hp : deriv (q 0) 0 = 0) : EventBox.BaseOrbit (state q) :=
  ⟨e.hasDerivAt_q _ (active_zero full), e.hasDerivAt_q _ (active_one full),
    e.dp, e.dq, hE, hx, hp⟩

/-- Every point of the signed substep lies within the majorant radius. -/
theorem substep_abs_le (hH : |H| ≤ 1/64) (hs : s ∈ uIcc t (t + H)) :
    |s - t| ≤ 1/64 := by
  rw [abs_le] at hH ⊢
  rcases mem_uIcc.mp hs with hs | hs <;> constructor <;> linarith only [hH.1, hH.2, hs.1, hs.2]

theorem State.Mem.aux_bounds (hu : u.Mem (state q t) true) (i : Fin 8) (hi : 2 ≤ i.val) :
    |q i t| ≤ (mass u true : ℝ) / unit ∧
    |deriv (q i) t| ≤ (mass u true : ℝ) / unit := by
  have hm := width_le_mass u i hi
  exact ⟨(hu.q i (Or.inl rfl)).abs_le_scaled ((le_max_left _ _).trans hm),
    (hu.d i (Or.inl rfl)).abs_le_scaled ((le_max_right _ _).trans hm)⟩

/-- The same polynomial data and rounded tail cover all active rows and
the two integrals measured from time zero. -/
private theorem mem_inflate {v : State B} (e : Equations q full) (hH : |H| ≤ 1/64)
    (hQ : ∀ i, active full i → ∀ s ∈ uIcc t (t + H), ∀ k,
      |jet (1/64) s (q i) k| ≤ 3 * ((mass u full : ℝ) / unit) * (1/8)^k)
    (hI : ∀ j, ∀ s ∈ uIcc t (t + H), |jet (1/64) s (density q j) 42| ≤ 2^18 * (1/8)^42)
    (hv : v.Mem (realPolynomial (state q t) H (fun i => jet H t (q i))
      (fun i => jet H t (deriv (deriv (q i)))) (fun j => jet H t (density q j)) 42) full) :
    (v.inflate (tail (mass u full))).Mem (state q (t + H)) full := by
  have hm := unit_le_mass u full
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact mem_pos_step (e.smooth i hi) hH hm (fun s hs => hQ i hi s hs 43) (hv.q i hi)
  · intro i hi
    exact mem_deriv_step (e.smooth i hi) hH hm (fun s hs => hQ i hi s hs 44) (hv.d i hi)
  · intro hf j
    exact mem_integral_step_from (s₀ := 0) (e.contDiff_density j) hH hm (hI j) (hv.integ hf j)

private theorem base_jets_at (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (s : ℝ) :
    (∀ k, |jet (1/64) s (q 0) k| ≤ (1/8)^k) ∧ (∀ k, |jet (1/64) s (q 1) k| ≤ (1/8)^k) :=
  Majorant.base_jets s (e.smooth _ (active_zero full)) (e.smooth _ (active_one full))
    e.low e.high (e.energy hE)

private theorem density_bound (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (j : Fin 2) (s : ℝ) :
    |jet (1/64) s (density q j) 42| ≤ 2^18 * (1/8)^42 := by
  obtain ⟨hx, hy⟩ := base_jets_at e hE s
  rw [show jet (1/64) s (density q j) 42 = _ from jet_integrand (1/64) s (1/2000)
    (e.smooth _ (active_zero full)) (e.smooth _ (active_one full))
    (e.smooth _ (active_base full j)) 42]
  refine Majorant.integrand_bound hx hy ?_
  fin_cases j
  · exact hx
  · exact hy

/-- At most the factor `3 * M` is needed for any of the eight positions.
All auxiliaries are estimated from their actual incoming enclosures. -/
theorem Equations.jet_bound (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q t) full)
    (hstep : |s - t| ≤ 1/64) (i : Fin 8) (hi : active full i) :
    ∀ k, |jet (1/64) s (q i) k| ≤ 3 * ((mass u full : ℝ) / unit) * (1/8)^k := by
  have hm := one_le_scaled_of_unit_le (unit_le_mass u full)
  by_cases hi' : i.val < 2
  · obtain ⟨hx, hy⟩ := base_jets_at e hE s
    intro k
    have hki : |jet (1/64) s (q i) k| ≤ (1/8)^k := by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hx k
      · exact hy k
    exact hki.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hm]))
  have hf := hi.resolve_right hi'
  subst full
  have hx := e.smooth _ (active_zero true)
  have hy := e.smooth _ (active_one true)
  have hu' := hu.aux_bounds
  have h₂₃ := Majorant.variation_jets hstep hx hy e.low e.high (e.energy hE)
    (e.smooth 2 (.inl rfl)) (e.smooth 3 (.inl rfl)) (e.eqn 2 (.inl rfl)) (e.eqn 3 (.inl rfl))
    (hu' 2 (by decide)).1 (hu' 2 (by decide)).2 (hu' 3 (by decide)).1 (hu' 3 (by decide)).2
  have h₄₅ := Majorant.variation_jets hstep hx hy e.low e.high (e.energy hE)
    (e.smooth 4 (.inl rfl)) (e.smooth 5 (.inl rfl)) (e.eqn 4 (.inl rfl)) (e.eqn 5 (.inl rfl))
    (hu' 4 (by decide)).1 (hu' 4 (by decide)).2 (hu' 5 (by decide)).1 (hu' 5 (by decide)).2
  have h₆₇ := Majorant.passive_jets hstep hx hy e.low e.high (e.energy hE)
    (e.smooth 6 (.inl rfl)) (e.smooth 7 (.inl rfl)) (e.eqn 6 (.inl rfl)) (e.eqn 7 (.inl rfl))
    (hu' 6 (by decide)).1 (hu' 6 (by decide)).2 (hu' 7 (by decide)).1 (hu' 7 (by decide)).2
  have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h₂₃.1
  · exact h₂₃.2
  · exact h₄₅.1
  · exact h₄₅.2
  · exact h₆₇.1
  · exact h₆₇.2

/-! ### The numerical outputs are independent of the storage representation. -/

namespace Scheme.Sound

variable {σ : Type} {sch : Scheme σ} {arr : σ → Array B}

private def decodeRows (arr : σ → Array B) (r : Rows σ) : Rows (Array B) :=
  ⟨r.q.map arr, r.d, r.integ⟩

private def decodeAux (arr : σ → Array B) (a : Derived σ) : Derived (Array B) :=
  ⟨a.sq.map arr, arr a.stiff, a.delta.map arr⟩

private def decode (arr : σ → Array B) (v : Table σ) : Table (Array B) :=
  ⟨decodeRows arr v.rows, decodeAux arr v.aux⟩

private theorem decode_init (hs : sch.Sound arr) (u : State B) (dt : B) :
    decode arr (sch.init u dt) = reference.init u dt := by
  simp only [decode, decodeRows, decodeAux, init, reference, Vector.map_replicate,
    Vector.map_ofFn, Function.comp_def, hs.push, hs.empty]

private theorem decode_extend (hs : sch.Sound arr) (full : Bool)
    (r : Rows σ) (a : Derived σ) (k : ℕ) :
    decodeAux arr (sch.extend full r a k) =
    reference.extend full (decodeRows arr r) (decodeAux arr a) k := by
  cases full <;> simp only [decodeAux, decodeRows, extend, variation, reference, hs.push,
    hs.square, hs.dot, Vector.map_ofFn, Function.comp_def, Vector.getElem_map,
    Vector.getElem_ofFn, Bool.false_eq_true, ite_false, ite_true, B.dotSelf_eq_dot]

private theorem decode_update (hs : sch.Sound arr) (dt : B) (full : Bool)
    (r : Rows σ) (a : Derived σ) (k : ℕ) :
    decodeRows arr (sch.update dt full r a k) =
    reference.update dt full (decodeRows arr r) (decodeAux arr a) k := by
  simp only [decodeRows, decodeAux, update, acceleration, reference, Vector.map_ofFn,
    Function.comp_def, Vector.getElem_map, Vector.getElem_ofFn, apply_ite arr, hs.push, hs.dot]

private theorem decode_sweep (hs : sch.Sound arr) (dt : B) (full : Bool)
    (k : ℕ) (v : Table σ) :
    decode arr (sch.sweep dt full k v) = reference.sweep dt full k (decode arr v) := by
  simp only [sweep, decode, hs.decode_update, hs.decode_extend]

private theorem decode_build (hs : sch.Sound arr) (u : State B) (dt : B)
    (full : Bool) (n : ℕ) :
    decode arr (sch.build u dt full n) = reference.build u dt full n := by
  induction n with
  | zero => exact hs.decode_init u dt
  | succ n ih =>
    change decode arr (sch.sweep dt full n (sch.build u dt full n)) =
      reference.sweep dt full n (reference.build u dt full n)
    rw [hs.decode_sweep, ih]

/-- The coefficient arithmetic agrees for arbitrary truncation orders. -/
theorem polynomial_eq_reference (hs : sch.Sound arr) (u : State B) (dt : B)
    (full : Bool) (n : ℕ) : sch.polynomial u dt full n = Taylor.polynomial u dt full n := by
  rw [Taylor.polynomial, Scheme.polynomial, Scheme.polynomial, ← hs.decode_build]
  simp only [read, decode, decodeRows, reference, Vector.getElem_map, hs.sum]

/-- A proved change of storage preserves the actual rounded outputs,
including inactive rows, and hence every subsequent test. -/
theorem advance_eq_reference (hs : sch.Sound arr) (u : State B) (dt : B)
    (full : Bool) : sch.advance u dt full = Taylor.advance u dt full := by
  rw [Scheme.advance, hs.polynomial_eq_reference]
  rfl

end Scheme.Sound

/-- Repeated substeps, with the adaptive mass evaluated inside each update. -/
def Scheme.steps {σ : Type} (sch : Scheme σ) (u : State B) (dt : B)
    (full : Bool) (n : ℕ) : State B := (fun v => sch.advance v dt full)^[n] u

def steps (u : State B) (dt : B) (full : Bool) (n : ℕ) : State B :=
  reference.steps u dt full n

variable {σ : Type} {sch : Scheme σ} {arr : σ → Array B}

theorem Scheme.Sound.steps_eq_reference (hs : sch.Sound arr) (u : State B) (dt : B)
    (full : Bool) (n : ℕ) : sch.steps u dt full n = Taylor.steps u dt full n := by
  unfold Taylor.steps Scheme.steps
  rw [show (fun v => sch.advance v dt full) = (fun v => reference.advance v dt full)
    from funext fun v => hs.advance_eq_reference v dt full]

theorem Scheme.steps_zero (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) :
    sch.steps u dt full 0 = u := rfl

theorem Scheme.steps_succ (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) (n : ℕ) :
    sch.steps u dt full (n + 1) = sch.advance (sch.steps u dt full n) dt full :=
  Function.iterate_succ_apply' _ _ _

/-- Split a run after the first `n` substeps. -/
theorem Scheme.steps_add (sch : Scheme σ) (u : State B) (dt : B) (full : Bool) (n m : ℕ) :
    sch.steps u dt full (n + m) = sch.steps (sch.steps u dt full n) dt full m := by
  rw [Nat.add_comm n m]
  exact Function.iterate_add_apply _ _ _ _

/-- A block certificate uses identical incoming and outgoing integer data at
its join. No containment test or enlargement at the join is needed. -/
theorem Scheme.steps_join {v w : State B} {n m : ℕ}
    (hv : sch.steps u dt full n = v) (hw : sch.steps v dt full m = w) :
    sch.steps u dt full (n + m) = w := by
  rw [sch.steps_add, hv, hw]

/-! ### Signed substeps and complete nominal flights -/

/-- Apply the analytic majorants and Taylor remainder to the very same
degree-42 polynomial enclosed by the integer sweeps. This is uniform over
every member of both input balls, including a correction through zero. -/
theorem Scheme.Sound.mem_advance (hs : sch.Sound arr) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q t) full)
    (hd : dt.Mem H) (hsize : 64 * dt.size ≤ unit) :
    (sch.advance u dt full).Mem (state q (t + H)) full := by
  have hH := hd.abs_le_step hsize
  have hp := hs.mem_polynomial hu hd (e.recurrence t H) 42
  exact mem_inflate (u := u) e hH
    (fun i hi _ hseg => e.jet_bound hE hu (substep_abs_le hH hseg) i hi)
    (fun j s _ => density_bound e hE j s) hp

theorem mem_advance (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hu : u.Mem (state q t) full) (hd : dt.Mem H) (hsize : 64 * dt.size ≤ unit) :
    (advance u dt full).Mem (state q (t + H)) full :=
  reference_sound.mem_advance e hE hu hd hsize

/-- All intermediate states of an arbitrary nominal block enclose the same
real solution. Each invocation recalculates `mass` from the new state. -/
theorem Scheme.Sound.mem_steps (hs : sch.Sound arr) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q t) full)
    (hd : dt.Mem H) (hsize : 64 * dt.size ≤ unit) (n : ℕ) :
    (sch.steps u dt full n).Mem (state q (t + n * H)) full := by
  induction n with
  | zero => simpa only [sch.steps_zero, Nat.cast_zero, zero_mul, add_zero] using hu
  | succ n ih =>
    rw [sch.steps_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact hs.mem_advance e hE ih hd hsize

theorem mem_steps (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hu : u.Mem (state q t) full) (hd : dt.Mem H) (hsize : 64 * dt.size ≤ unit) (n : ℕ) :
    (steps u dt full n).Mem (state q (t + n * H)) full :=
  reference_sound.mem_steps e hE hu hd hsize n

/-- One full nominal integration before the separate event correction. -/
theorem Scheme.Sound.mem_256 (hs : sch.Sound arr) (e : Equations q full)
    (hE : EventBox.energy (state q 0) = 1001/2000) (hu : u.Mem (state q 0) full)
    (hd : dt.Mem (H / 256)) (hsize : 64 * dt.size ≤ unit) :
    (sch.steps u dt full 256).Mem (state q H) full := by
  have hp := hs.mem_steps e hE hu hd hsize 256
  rw [show 0 + ((256 : ℕ) : ℝ) * (H / 256) = H by push_cast; ring] at hp
  exact hp

theorem mem_256 (e : Equations q full) (hE : EventBox.energy (state q 0) = 1001/2000)
    (hu : u.Mem (state q 0) full) (hd : dt.Mem (H / 256)) (hsize : 64 * dt.size ≤ unit) :
    (steps u dt full 256).Mem (state q H) full :=
  reference_sound.mem_256 e hE hu hd hsize

end Kirchhoff.Certificate.Taylor
