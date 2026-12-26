module

public import Kirchhoff.Slow.Division
public import Kirchhoff.Slow.LocalFlow
public import Kirchhoff.Slow.PlanarArc

@[expose] public section

/-!
# Canonical lifted flights between two successive hits

A compactly supported extension of the augmented vector field is used
only to produce a smooth local representative. Uniqueness before the first
hit identifies its actual flight, terminal state and integrated slow
increment with quantities defined directly by the unmodified equations.
-/

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Kirchhoff.Slow.Flight

open Certificate.Event Certificate.Physical
open Coordinates (Pair)
open Rotation (State)
open Arc (Data)
open Section (Side lowPair highPair)
open PlanarArc (index other curve lowPair_curve highPair_curve curve_zero)

abbrev β : ℝ := 1 / 2000
abbrev level : ℝ := 1001 / 2000
abbrev ν (s : Side) : ℝ := frequencies (index s)
abbrev μ (s : Side) : ℝ := frequencies (other (index s))

/-- A flight of the original lifted equations, ending at the first positive
zero of the low velocity. -/
structure IsFlight (s : Side) (δ : ℝ) (d : Data) (z : ℝ → State) (T : ℝ) : Prop where
  pos : 0 < T
  start : z 0 = Section.embed s β level d
  solves : Arc.Solves β (ν s) (μ s) δ d.1 z T
  hit : (lowPair s (z T)).2 = 0
  first : ∀ t ∈ Ioo 0 T, (lowPair s (z t)).2 ≠ 0

def Exists (s : Side) (δ : ℝ) (d : Data) : Prop :=
  ∃ w : ℝ × (ℝ → State), IsFlight s δ d w.2 w.1

def chosen (s : Side) (δ : ℝ) (d : Data) : ℝ × (ℝ → State) := by
  classical
  exact if h : Exists s δ d then Classical.choose h else 0

def duration (s : Side) (δ : ℝ) (d : Data) : ℝ := (chosen s δ d).1
def arc (s : Side) (δ : ℝ) (d : Data) : ℝ → State := (chosen s δ d).2
def terminal (s : Side) (δ : ℝ) (d : Data) : State := arc s δ d (duration s δ d)
def increment (s : Side) (δ : ℝ) (d : Data) : Pair :=
  Arc.integrated β (ν s) (μ s) δ d.1 (arc s δ d) (duration s δ d)
def fast (s : Side) (δ : ℝ) (i : Fin 91) (d : Data) : Pair :=
  highSign i.val • highPair s (terminal s δ d)

section Canonical

variable {s : Side} {δ : ℝ} {d : Data} {z z' : ℝ → State} {T T' : ℝ}

theorem Exists.spec (h : Exists s δ d) : IsFlight s δ d (arc s δ d) (duration s δ d) := by
  unfold arc duration chosen
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem IsFlight.exists (h : IsFlight s δ d z T) : Exists s δ d := ⟨(T, z), h⟩

theorem IsFlight.time_le (h : IsFlight s δ d z T) (h' : IsFlight s δ d z' T') : T ≤ T' := by
  by_contra! ht
  have hm : T' ∈ uIcc 0 T := by rw [uIcc_of_le h.pos.le]; exact ⟨h'.pos.le, ht.le⟩
  have he := (h.solves.restrict hm).eqOn h'.solves (h.start.trans h'.start.symm)
  exact h.first T' ⟨h'.pos, ht⟩ (by rw [he right_mem_uIcc, h'.hit])

theorem IsFlight.duration_eq (h : IsFlight s δ d z T) : duration s δ d = T :=
  le_antisymm (h.exists.spec.time_le h) (h.time_le h.exists.spec)

theorem IsFlight.eqOn (h : IsFlight s δ d z T) : EqOn (arc s δ d) z (uIcc 0 T) := by
  have h' := h.exists.spec
  rw [h.duration_eq] at h'
  exact h'.solves.eqOn h.solves (h'.start.trans h.start.symm)

theorem IsFlight.terminal_eq (h : IsFlight s δ d z T) : terminal s δ d = z T := by
  rw [terminal, h.duration_eq]
  exact h.eqOn right_mem_uIcc

theorem IsFlight.increment_eq (h : IsFlight s δ d z T) :
    increment s δ d = Arc.integrated β (ν s) (μ s) δ d.1 z T := by
  rw [increment, h.duration_eq, Arc.integrated, Arc.integrated]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (Arc.rate _ _ _ _ _) (h.eqOn ht)

theorem Exists.update (h : Exists s δ d) :
    (terminal s δ d).1.2 = d.2.2 + d.1 • increment s δ d := by
  have hu := h.spec.solves.update
  rw [h.spec.start, Section.embed, Section.slow_state] at hu
  exact hu

end Canonical


variable {a : Pair} {full : Bool}

theorem flight_zero_of_pos (s : Side) (δ : ℝ) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    IsFlight s δ (0, a, η) (curve (index s) a η) (time a) := by
  obtain ⟨ht, hp, _, hn⟩ := time_spec_of_pos (z := a) hz
  refine ⟨ht, curve_zero hz s η, PlanarArc.solves_of_pos hz hq _ η δ _, ?_, ?_⟩
  · rw [lowPair_curve]
    exact hp
  · intro t h
    rw [lowPair_curve]
    exact (hn t h).ne

theorem fast_zero_of_pos (s : Side) (δ : ℝ) (i : Fin 91) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    fast s δ i (0, a, η) = returnMap i a := by
  rw [fast, (flight_zero_of_pos s δ hz hq η).terminal_eq, highPair_curve]
  rfl

theorem increment_zero_of_pos (s : Side) (δ : ℝ) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    increment s δ (0, a, η) =
      (phaseC a (time a) (index s) * η.2, -phaseD a (time a) (index s) * sin η.1 * cos η.1) := by
  rw [(flight_zero_of_pos s δ hz hq η).increment_eq]
  exact PlanarArc.integrated_zero_of_pos hz hq _ _ _ _

theorem fast_zero (s : Side) (δ : ℝ) (i : Fin 91) (h : Certificate.Section.InBox i full a.1 a.2)
    (η : Pair) : fast s δ i (0, a, η) = returnMap i a :=
  fast_zero_of_pos s δ i h.x_pos (lt_trans (by norm_num) h.high_pair) η

theorem increment_zero (s : Side) (δ : ℝ) {i : Fin 91} (h : Certificate.Section.InBox i full a.1 a.2)
    (η : Pair) : increment s δ (0, a, η) =
      (phaseC a (time a) (index s) * η.2, -phaseD a (time a) (index s) * sin η.1 * cos η.1) :=
  increment_zero_of_pos s δ h.x_pos (lt_trans (by norm_num) h.high_pair) η


end Kirchhoff.Slow.Flight
