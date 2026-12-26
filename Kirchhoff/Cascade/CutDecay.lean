module

public import Kirchhoff.Cascade.Cut

@[expose] public section

/-!
# Continuation of a fixed-energy connection between the prescribed marks

The local charts are used only on the closure of the actual visits. The
compactification by the two limiting marked points avoids a global return
map, and the central flight does not have to be a period.
-/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped Topology ContDiff

namespace Kirchhoff.Cascade.Cut

open Modal Modal.Mark Slow.Continuation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}

/-- The two estimates use distance in whole periods from the respective cuts. -/
structure Geometric (μ C : ℝ) (x : ℤ →ᵇ Coords r) (l u : Coords r) : Prop where
  past : ∀ n : ℕ, ‖x (-(n:ℤ)) - l‖ ≤ C * Real.exp (-μ * n)
  future : ∀ n : ℕ, ‖x ((n:ℤ)+1) - u‖ ≤ C * Real.exp (-μ * n)

/-- Physical frequencies vary while the stiffness offset and energy stay fixed. -/
structure Continued (b : Cut r k) (μ C K : ℝ) (p : Base ι) (x : ℤ →ᵇ Coords r)
    (l u : Coords r) : Prop extends b.Orbit p x where
  first : b.Fixed 0 p l
  last : b.Fixed 2 p u
  geometric : Geometric μ C x l u
  inverse : Bilateral.HasInverse (b.matrix p x) (fun _ => 1) K
  inside : ∀ j, closure ((fun n => (p,x n)) '' {n | tag n = j}) ⊆ b.source j

variable (b)

theorem smooth_target : ContDiff ℝ ∞ b.target :=
  contDiff_fst.prodMk (b.frame.symm.contDiff.comp contDiff_snd)

theorem open_domain (j : Fin 3) : IsOpen (b.domain j) := by
  fin_cases j
  · exact b.left.isOpen_source
  · exact b.fly.isOpen_source
  · exact b.right.isOpen_source.preimage b.smooth_target.continuous

theorem smooth_time {j : Fin 3} {w : Params r} (h : w ∈ b.domain j) :
    ContDiffAt ℝ ∞ (b.time j) w := by
  fin_cases j
  · exact b.left.contDiffAt_time h
  · exact b.fly.contDiffAt_time h
  · exact (b.right.contDiffAt_time (p := b.target w) h).comp w b.smooth_target.contDiffAt

theorem open_source (j : Fin 3) : IsOpen (b.source j) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro w hw
  exact inter_mem ((b.open_domain j).mem_nhds hw.1)
    ((b.smooth_time (j := j) hw.1).continuousAt (lt_mem_nhds hw.2))

theorem smooth_map {j : Fin 3} {w : Params r} (h : w ∈ b.source j) :
    ContDiffAt ℝ ∞ (b.map j) w := by
  fin_cases j
  · exact b.left.contDiffAt_map h.1
  · exact b.frame.contDiff.contDiffAt.comp w (b.fly.contDiffAt_map h.1)
  · exact b.frame.contDiff.contDiffAt.comp w
      ((b.right.contDiffAt_map (p := b.target w) h.1).comp w b.smooth_target.contDiffAt)

theorem smooth_on (j : Fin 3) :
    ContDiffOn ℝ ∞ (b.map j) (b.source j) :=
  fun _ h => (b.smooth_map h).contDiffWithinAt

variable {b} {p : Base ι} {x : ℤ →ᵇ Coords r} {l u : Coords r}

@[simp] theorem tag_zero : tag 0 = 1 := rfl
theorem tag_left {n : ℤ} (h : n < 0) : tag n = 0 := by simp [tag,h]
theorem tag_right {n : ℤ} (h : 0 < n) : tag n = 2 := by simp [tag,not_lt.mpr h.le,h.ne']

end Kirchhoff.Cascade.Cut
