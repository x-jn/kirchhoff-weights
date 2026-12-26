module

public import Kirchhoff.Slow.Flight
public import Kirchhoff.Slow.PhysicalSigns
public import Kirchhoff.Dynamics.Nearby

@[expose] public section

/-!
# Identification with the planar dynamics at the two ends

Start on a distinguished plane and follow the two active modes, with the
actual frequencies, until the first zero of the low velocity. This gives
the entire lifted flight, including the first hit, the sign convention,
and the vanishing slow increment. In particular, the argument does not
require the input high pair to lie on a periodic trajectory.
-/

noncomputable section

open Real Set

namespace Kirchhoff.Slow.Flight

open Certificate.Event
open Coordinates (Pair)
open Rotation (State)
open Section (Side lowPair highPair)
open PhysicalLift (order axis)
open PlanarArc (index other)

/-- Frequency of the surviving member of the split pair. -/
def surviving (s : Side) (right : Bool) (ε : ℝ) : ℝ :=
  if right then (1 + ε ^ 2) * ν s else ν s

/-- The two active frequencies, in low-high order. -/
def active (s : Side) (right : Bool) (δ ε : ℝ) : Nearby.Freq :=
  match s with
  | .low => ![surviving s right ε, μ s + ε ^ 2 * δ]
  | .high => ![μ s + ε ^ 2 * δ, surviving s right ε]

theorem active_order (s : Side) (right : Bool) (δ ε : ℝ) (k : Fin 2) :
    PhysicalLift.frequencies (order s right) (ν s) (μ s) δ ε k.castSucc =
      active s right δ ε k := by
  cases s <;> cases right <;> fin_cases k <;> rfl

@[simp] theorem active_index (s : Side) (right : Bool) (δ ε : ℝ) :
    active s right δ ε (index s) = surviving s right ε := by cases s <;> rfl

@[simp] theorem active_other (s : Side) (right : Bool) (δ ε : ℝ) :
    active s right δ ε (other (index s)) = μ s + ε ^ 2 * δ := by cases s <;> rfl

@[simp] theorem active_zero (s : Side) (right : Bool) (δ : ℝ) :
    active s right δ 0 = Certificate.Physical.frequencies := by
  funext k
  cases s <;> cases right <;> fin_cases k <;>
    simp [active, surviving, μ, ν, index, other]

/-- One active phase pair in a nearby planar solution. -/
def moving (f : Nearby.Freq) (a : Pair) (k : Fin 2) (t : ℝ) : Pair :=
  ((Nearby.G ((f, a), t)).1 k, (Nearby.G ((f, a), t)).2 k)

theorem moving_deriv (f : Nearby.Freq) (a : Pair) (k : Fin 2) (t : ℝ) :
    HasDerivAt (moving f a k)
      (Rotation.osc (f k) (Nearby.c ((f, a), t)) (moving f a k t)) t := by
  obtain ⟨hx, hv⟩ := Modal.hasDerivAt_field_iff.mp (Nearby.path_deriv (f, a) t)
  exact (hx k).prodMk (hv k)

variable {a : Pair}

theorem moving_ne (f : Nearby.Freq) (ha : a ∈ Certificate.Physical.domain)
    (hq : 0 < Coordinates.sq a) (k : Fin 2) (t : ℝ) : moving f a k t ≠ 0 := by
  intro h
  have he : (Certificate.Physical.initial a).1 k = 0 ∧ (Certificate.Physical.initial a).2 k = 0 :=
    (Modal.flow_pair_zero_iff β f (Certificate.Physical.initial a) k t).mp
      ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  fin_cases k
  · exact (show 0 < Certificate.Section.x a.1 a.2 from ha).ne' he.1
  · exact (Coordinates.sq_pos_iff a).mp hq (Prod.ext he.1 he.2)

/-- The planar motion placed on one distinguished coordinate plane. -/
def onAxis (s : Side) (right : Bool) (f : Nearby.Freq) (a : Pair) (t : ℝ) : State :=
  ((moving f a (index s) t, axis right), moving f a (other (index s)) t)

@[simp] theorem low_onAxis (s : Side) (right : Bool) (f : Nearby.Freq) (a : Pair) (t : ℝ) :
    lowPair s (onAxis s right f a t) = (Nearby.x ((f, a), t), Nearby.p ((f, a), t)) := by
  cases s <;> rfl

@[simp] theorem high_onAxis (s : Side) (right : Bool) (f : Nearby.Freq) (a : Pair) (t : ℝ) :
    highPair s (onAxis s right f a t) = (Nearby.y ((f, a), t), Nearby.v ((f, a), t)) := by
  cases s <;> rfl

theorem base_onAxis (s : Side) (f : Nearby.Freq) (a : Pair) (t : ℝ) :
    Rotation.base β (moving f a (index s) t) (moving f a (other (index s)) t) =
      Nearby.c ((f, a), t) := by
  simp only [Rotation.base, moving, Nearby.c, Modal.coeff, Fin.sum_univ_two]
  cases s
  · rfl
  · exact congrArg (β + ·) (add_comm _ _)

theorem field_onAxis (s : Side) (right : Bool) (δ ε : ℝ) (a : Pair) (t : ℝ) :
    let f := active s right δ ε
    let c := Nearby.c ((f, a), t)
    Rotation.field β (ν s) (μ s) δ ε (onAxis s right f a t) =
      ((Rotation.osc (f (index s)) c (moving f a (index s) t), 0),
        Rotation.osc (f (other (index s))) c (moving f a (other (index s)) t)) := by
  cases right <;> simp only [onAxis, axis, Rotation.field_left_plane,
    Rotation.field_right_plane, base_onAxis, active_index, active_other] <;> rfl

theorem onAxis_deriv (s : Side) (right : Bool) (δ ε : ℝ) (a : Pair) (t : ℝ) :
    let z := onAxis s right (active s right δ ε) a
    HasDerivAt z (Rotation.field β (ν s) (μ s) δ ε (z t)) t := by
  dsimp only
  rw [field_onAxis]
  exact ((moving_deriv _ a _ t).prodMk (hasDerivAt_const t _)).prodMk (moving_deriv _ a _ t)

theorem onAxis_valid (s : Side) (right : Bool) (f : Nearby.Freq) (ε : ℝ)
    (ha : a ∈ Certificate.Physical.domain) (hq : 0 < Coordinates.sq a) (t : ℝ) :
    (ε, onAxis s right f a t) ∈ Rotation.valid := by
  have hx := (Coordinates.sq_pos_iff _).mpr (moving_ne f ha hq (index s) t)
  refine ⟨hx, ?_⟩
  change 0 < Rotation.gap ε (onAxis s right f a t)
  have he : (axis right).2 = 0 := by cases right <;> rfl
  simpa [Rotation.gap, onAxis, Coordinates.aux, he, Coordinates.sq] using hx

theorem root_axis (s : Side) (right : Bool) (ε : ℝ)
    (ha : a ∈ Certificate.Physical.domain) :
    Section.root s β level (ε, a, axis right) = Certificate.Section.x a.1 a.2 := by
  have hx : 0 < Section.position β level a := by
    rw [Section.position_fixed]
    exact ha
  have he : (axis right).2 = 0 := by cases right <;> rfl
  exact (Section.root_zero_momentum s (p := (ε, a, axis right)) (E := level)
    (show 0 < β by norm_num [β]) hx he).trans (Section.position_fixed a)

theorem onAxis_zero (s : Side) (right : Bool) (f : Nearby.Freq) (ε : ℝ)
    (ha : a ∈ Certificate.Physical.domain) :
    onAxis s right f a 0 = Section.embed s β level (ε, a, axis right) := by
  rw [Section.embed, root_axis s right ε ha]
  simp only [onAxis, moving, Nearby.G_zero]
  cases s <;> rfl

theorem flight_axis_of_pos (s : Side) (right : Bool) (δ ε : ℝ)
    (h : 0 < active s right δ ε 0) (ha : a ∈ Certificate.Physical.domain)
    (hq : 0 < Coordinates.sq a) :
    IsFlight s δ (ε, a, axis right) (onAxis s right (active s right δ ε) a)
      (Nearby.time (active s right δ ε) a) := by
  obtain ⟨ht, hp, _, hn⟩ := Nearby.time_spec_of_pos (z := a) h ha
  refine ⟨ht, onAxis_zero _ _ _ _ ha, fun t _ =>
    ⟨onAxis_valid s right _ ε ha hq t, onAxis_deriv s right δ ε a t⟩, ?_, ?_⟩
  · rw [low_onAxis]
    exact hp
  · intro t ht'
    rw [low_onAxis]
    exact (hn t ht').ne

theorem fast_axis_of_pos (s : Side) (right : Bool) (δ ε : ℝ) (i : Fin 91)
    (h : 0 < active s right δ ε 0) (ha : a ∈ Certificate.Physical.domain)
    (hq : 0 < Coordinates.sq a) :
    fast s δ i (ε, a, axis right) = Nearby.returnMap (active s right δ ε) i a := by
  rw [fast, (flight_axis_of_pos s right δ ε h ha hq).terminal_eq, high_onAxis]
  rfl

variable {full : Bool}

theorem flight_axis (s : Side) (right : Bool) (δ ε : ℝ) {i : Fin 91}
    (h : 0 < active s right δ ε 0) (ha : Certificate.Section.InBox i full a.1 a.2) :
    IsFlight s δ (ε, a, axis right) (onAxis s right (active s right δ ε) a)
      (Nearby.time (active s right δ ε) a) :=
  flight_axis_of_pos s right δ ε h ha.x_pos (lt_trans (by norm_num) ha.high_pair)

theorem fast_axis (s : Side) (right : Bool) (δ ε : ℝ) (i : Fin 91)
    (h : 0 < active s right δ ε 0) (ha : Certificate.Section.InBox i full a.1 a.2) :
    fast s δ i (ε, a, axis right) = Nearby.returnMap (active s right δ ε) i a :=
  fast_axis_of_pos s right δ ε i h ha.x_pos (lt_trans (by norm_num) ha.high_pair)

theorem duration_axis (s : Side) (right : Bool) (δ ε : ℝ) {i : Fin 91}
    (h : 0 < active s right δ ε 0) (ha : Certificate.Section.InBox i full a.1 a.2) :
    duration s δ (ε, a, axis right) = Nearby.time (active s right δ ε) a :=
  (flight_axis s right δ ε h ha).duration_eq

theorem increment_axis (s : Side) (right : Bool) (δ ε : ℝ) {i : Fin 91}
    (h : 0 < active s right δ ε 0) (ha : Certificate.Section.InBox i full a.1 a.2) :
    increment s δ (ε, a, axis right) = 0 := by
  have hf := flight_axis s right δ ε h ha
  rw [hf.increment_eq]
  apply hf.solves.integrated_plane
  cases right <;> simp [onAxis, axis]

end Kirchhoff.Slow.Flight
