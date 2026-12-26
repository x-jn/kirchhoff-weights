module

public import Kirchhoff.Cascade.ProfileFlight
public import Kirchhoff.Cascade.Cut

@[expose] public section

/-!
# The physical reference on a complete edge

The two tails use marked full-period branches. A single branch joins
their cuts at indices zero and one. Inputs are physical states, one
fixed frequency array, and the prescribed stopping windows. The
identities with the section maps and derivatives below are consequences
of those physical flights.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Reference

open Kirchhoff.Modal Gluing ProfileFlight UniformInverse
open Set Filter
open scoped ContDiff Topology

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {β E μ L : ℝ} {ν : ι → ℝ} {o k : ι} {x y : State ι}


/-- A positive flight of the physical system, with the stopping time
in the chosen window. Earlier crossings are allowed. -/
structure Link (β E : ℝ) (ν : ι → ℝ) (b : Mark.Branch o k)
    (x y : State ι) : Prop where
  marked : x ∈ Mark.sectionSet β E o
  source : (((β,E),ν), Mark.read o x) ∈ b.source
  flight : ∃ τ ∈ b.window, 0 < τ ∧ flow β ν x τ = y
  hit : y.1 k = 0

namespace Link

variable {b : Mark.Branch o k} (h : Link β E ν b x y)
include h

theorem time_eq {τ : ℝ} (hw : τ ∈ b.window) (hf : flow β ν x τ = y) :
    b.time (((β,E),ν), Mark.read o x) = τ := by
  apply (b.unique _ h.source _ hw).mp
  change (flow β ν (Mark.lift β E o (Mark.read o x)) τ).1 k = 0
  rw [Mark.lift_read h.marked, hf, h.hit]

theorem hit_eq : b.hit (((β,E),ν), Mark.read o x) = y := by
  obtain ⟨τ, hw, _, hf⟩ := h.flight
  unfold Mark.Branch.hit
  rw [h.time_eq hw hf]
  change flow β ν (Mark.lift β E o (Mark.read o x)) τ = y
  rw [Mark.lift_read h.marked, hf]

theorem time_pos : 0 < b.time (((β,E),ν), Mark.read o x) := by
  obtain ⟨τ, hw, ht, hf⟩ := h.flight
  rwa [h.time_eq hw hf]


theorem target : y ∈ Mark.sectionSet β E k := by
  rw [← h.hit_eq]
  exact b.hit_mem h.source

theorem map : b.flight ((β,E),ν) (Mark.read o x) = Mark.read k y := by
  unfold Mark.Branch.flight Mark.Branch.map
  rw [h.hit_eq]

theorem profile (e : J ≃ Axis o) (d : J ≃ Axis k) :
    transform e d b ((β,E),ν) ((coordinates e).symm (Mark.read o x)) =
      (coordinates d).symm (Mark.read k y) := by
  rw [transform_symm, h.map]

omit h in
theorem of_branch {u : Mark.Coords o} (hs : (((β,E),ν),u) ∈ b.source)
    (ht : 0 < b.time (((β,E),ν),u)) :
    Link β E ν b (Mark.lift β E o u) (Mark.lift β E k (b.flight ((β,E),ν) u)) := by
  have hy : Mark.lift β E k (b.flight ((β,E),ν) u) = b.hit (((β,E),ν),u) :=
    b.start_advance hs
  have hadm := b.valid hs
  have hm : u ∈ Mark.domain β E o := hadm
  have hsec := Mark.lift_mem_section hm
  have hhit := Mark.lift_x β E k (b.flight ((β,E),ν) u)
  refine ⟨hsec, ?_, ?_, hhit⟩
  · rwa [Mark.read_lift]
  · refine ⟨b.time (((β,E),ν),u), b.time_mem _ hs, ht, ?_⟩
    exact hy.symm

end Link


section Physical

open BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {o k : ι} {ν : ι → ℝ}
    (b : Cut o k) (β E : ℝ) (x : ℤ →ᵇ Mark.Coords o)

/-- The position and velocity of every physical oscillator, including
the marked one. The frame is undone on the final side. -/
def phase (n : ℤ) : State ι :=
  if n ≤ 0 then Mark.lift β E o (x n) else Mark.lift β E k (b.frame.symm (x n))

/-- The time used in the physical reference transfer. -/
def duration (ν : ι → ℝ) (n : ℤ) : ℝ :=
  b.time (Cut.tag n) (((β,E),ν), x n)

variable {b β E x} (hx : b.Orbit ((β,E),ν) x)
include hx

theorem duration_pos (n : ℤ) : 0 < duration b β E x ν n := (hx.mem n).2

theorem link_left {n : ℤ} (hn : n < 0) :
    Link β E ν b.left (phase b β E x n) (phase b β E x (n+1)) := by
  have hm := hx.mem n
  have he := hx.step n
  rw [show Cut.tag n = 0 by simp [Cut.tag, hn]] at hm he
  rw [phase, phase, ite_eq_left hn.le, ite_eq_left (by omega), he]
  exact Link.of_branch hm.1 hm.2


theorem link_central :
    Link β E ν b.fly (phase b β E x 0) (phase b β E x 1) := by
  have hm := hx.mem 0
  have he : x 1 = b.frame (b.fly.map (((β,E),ν), x 0)) := hx.step 0
  rw [phase, phase, ite_eq_left le_rfl, ite_eq_right (by decide), he,
    b.frame.symm_apply_apply]
  exact Link.of_branch hm.1 hm.2

theorem link_right {n : ℤ} (hn : 0 < n) :
    Link β E ν b.right (phase b β E x n) (phase b β E x (n+1)) := by
  have hm := hx.mem n
  have he := hx.step n
  have ht : Cut.tag n = 2 := by
    rw [Cut.tag, ite_eq_right hn.not_gt, ite_eq_right hn.ne']
  rw [ht] at hm he
  change x (n+1) = b.frame (b.right.map (((β,E),ν), b.frame.symm (x n))) at he
  rw [phase, phase, ite_eq_right hn.not_ge, ite_eq_right (by omega), he,
    b.frame.symm_apply_apply]
  exact Link.of_branch hm.1 hm.2


theorem phase_marked (n : ℤ) :
    phase b β E x n ∈ Mark.sectionSet β E (if n ≤ 0 then o else k) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_left hn.le]
    exact (link_left hx hn).marked
  · rw [ite_eq_left le_rfl]
    exact (link_central hx).marked
  · rw [ite_eq_right hn.not_ge]
    exact (link_right hx hn).marked

theorem flow_duration (n : ℤ) :
    flow β ν (phase b β E x n) (duration b β E x ν n) = phase b β E x (n+1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have he := (link_left hx hn).hit_eq
    rw [phase, ite_eq_left hn.le, Mark.read_lift] at he
    rw [duration, show Cut.tag n = 0 by simp [Cut.tag, hn], phase, ite_eq_left hn.le]
    exact he
  · have he := (link_central hx).hit_eq
    rw [phase, ite_eq_left le_rfl, Mark.read_lift] at he
    rw [phase, ite_eq_left le_rfl]
    exact he
  · have he := (link_right hx hn).hit_eq
    have ht : Cut.tag n = 2 := by
      rw [Cut.tag, ite_eq_right hn.not_gt, ite_eq_right hn.ne']
    rw [phase, ite_eq_right hn.not_ge, Mark.read_lift] at he
    rw [duration, ht, phase, ite_eq_right hn.not_ge]
    exact he

end Physical

end Kirchhoff.Cascade.Trial.Reference
