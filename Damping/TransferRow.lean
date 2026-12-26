module

public import Damping.TransferEmbed
public import Damping.TransferLift
public import Weights.OldCutGuard
public import Weights.OldCutPair

@[expose] public section

/-!
# Frozen comparison arcs in the actual marked charts

A row specifies the edge, the integer visit, and the physical placement
of its two or three axes. It is independent of the readings and of the
error radii in the trial. Its chart contains all parameter values used
on that edge.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade
open Kirchhoff.Modal.Mark (Coords)
open Kirchhoff.Weights.Old
open Set (Icc)
open Finset BoundedContinuousFunction

structure Row (ι : Type*) where
  size : ℕ
  left : Fin size
  right : Fin size
  cut : Cut left right
  place : Fin size ↪ ι
  h : Fin size → ℝ
  x : (ℝ × ℝ) → ℤ →ᵇ Coords left
  index : ℤ

variable {ι : Type*} {Q : Set (ℝ × ℝ)}

namespace Row

variable (w : Row ι)

def data (q : ℝ × ℝ) := (q,w.h)

def state (q : ℝ × ℝ) := cutState w.cut (w.data q) (w.x q) w.index

def arc (q : ℝ × ℝ) := cutFlow w.cut (w.data q) (w.x q) w.index

def time (q : ℝ × ℝ) := cutTime w.cut (w.data q) (w.x q) w.index

def entry := omitted w.left w.right w.index

def exit := omitted w.left w.right (w.index+1)

def y (q : ℝ × ℝ) := View.pos w.place (w.arc q)

def v (q : ℝ × ℝ) := View.vel w.place (w.arc q)

def rate := Function.extend w.place w.h 0

def node (q : ℝ × ℝ) (i : ℤ) := cutState w.cut (w.data q) (w.x q) i

theorem rate_at (i : Fin w.size) : w.rate (w.place i) = w.h i :=
  w.place.injective.extend_apply w.h 0 i

theorem arc_start (q : ℝ × ℝ) : w.arc q 0 = w.state q := Kirchhoff.Modal.flow_zero ..

theorem arc_next (q : ℝ × ℝ) (h : w.cut.Orbit (w.data q) (w.x q)) :
    w.arc q (w.time q) = w.node q (w.index+1) := cut_next h _

theorem y_zero (q : ℝ × ℝ) (i : Fin w.size) :
    w.y q (w.place i) 0 = (w.state q).1 i := by simp only [y,View.pos_apply,w.arc_start]

theorem v_zero (q : ℝ × ℝ) (i : Fin w.size) :
    w.v q (w.place i) 0 = (w.state q).2 i := by simp only [v,View.vel_apply,w.arc_start]

theorem arrival (q : ℝ × ℝ) (h : w.cut.Orbit (w.data q) (w.x q)) (i : Fin w.size) :
    (w.y q (w.place i) (w.time q),w.v q (w.place i) (w.time q)) =
      pairOf (w.node q (w.index+1)) i := by
  simp only [y,v,View.pos_apply,View.vel_apply,w.arc_next q h,pairOf]

structure Regular (w : Row ι) (Q : Set (ℝ × ℝ)) (C T J m D δ : ℝ) : Prop where
  positive : 0 < δ
  last : D < T
  margin : 0 < m
  speed : 2*m ≤ w.h w.exit * δ
  lower : 1 ≤ C * (2*δ)
  root : rootPrice C ≤ J
  orbit : ∀ q ∈ Q, w.cut.Orbit (w.data q) (w.x q)
  windows : ∀ q ∈ Q, w.cut.Windows (w.data q) (w.x q) D δ δ δ δ
  frame : ∀ z, ‖w.cut.frame z‖ = ‖z‖
  shifts : ∀ q ∈ Q, ∀ q' ∈ Q, ‖w.x q - w.x q'‖ ≤ J * dist q q'
  bounds : ∀ q ∈ Q, View.Conditions q.1 C T w.h
  energy : ∀ q ∈ Q, q.2 ≤ C

end Row

def guide (w : ℕ → Row ι) (q t : ℕ → Q) (x y : ℕ → ℝ) (δ : ℝ) : Guide ι Q where
  source := q
  arrive := t
  deviation := x
  targetError := y
  idealFreq u := (w u).rate
  y u p := (w u).y p.val
  w u p := (w u).v p.val
  duration u p := (w u).time p.val
  low u := (w u).place (w u).exit
  center u := (w u).time (q u).val
  width _ := δ
  sign _ := 1

end Damping.Transfer.Modal
