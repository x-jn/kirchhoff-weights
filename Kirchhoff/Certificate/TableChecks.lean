module

public import Kirchhoff.Certificate.Input
public import Kirchhoff.Certificate.TableMem
public import Kirchhoff.Dynamics.Words

@[expose] public section

/-! # Integer certificate for the frame inequalities and frequency windows

The receiving frame has a positive determinant. Its inverse sends a column
to a pair with common denominator `unit * det`. Multiplication by the dyadic
box radius is handled by cross multiplication. No division, square root
or rounding is used in these tests.
-/

namespace Kirchhoff.Certificate.Table

open Itinerary

/-- The final hit of the long word has the extra high-mode flip. -/
def exitSign (i : Node) : ℤ := if i.val < 90 then -1 else 1

/-- The two numerators of the inverse frame, applied to an interval column. -/
def project (r : Input) (x y : I) : I × I :=
  ( (x.scale (frameDen * r.d)).add (y.scale (-(frameDen * r.b))),
    (x.scale (-(frameDen * r.c))).add (y.scale (frameDen * r.a)) )

def delta (i : Node) (x : I) (v : ℤ) : I :=
  (x.scale (exitSign i)).add (I.point (-(v * 2 ^ 26)))

/-- Common denominator, image of zero, and the derivative entries in row order. -/
structure Projected where
  den : ℤ
  e : I
  f : I
  a : I
  b : I
  c : I
  d : I

def onEdge (i j : Node) : Projected :=
  let r := input j
  let o := output i
  let ef := project r (delta i o.y r.y) (delta i o.v r.v)
  let ac := project r (o.yu.scale (exitSign i)) (o.vu.scale (exitSign i))
  let bd := project r (o.ys.scale (exitSign i)) (o.vs.scale (exitSign i))
  ⟨unit * r.det, ef.1, ef.2, ac.1, bd.1, ac.2, bd.2⟩

def Projected.low (p : Projected) : ℤ := p.a.aligned.lo
def Projected.high (p : Projected) : ℤ := p.a.aligned.hi

/-- Strict inclusion tests after clearing positive denominators. The first two
inequalities use the row scale from §1. The last two use the extreme and
midpoint pivots of Appendix B, including the centre term. -/
def Passed (p : Projected) : Prop :=
  0 < p.den ∧ 0 < p.low ∧ p.low ≤ p.high ∧
  250 * ((p.den + p.b.mag) * radiusNum + p.e.mag * nodeDen) <
    231 * p.low * radiusNum ∧
  250 * ((p.c.mag + p.d.mag) * radiusNum + p.f.mag * nodeDen) <
    231 * p.den * radiusNum ∧
  250 * ((p.high - p.low + p.den + p.b.mag) * radiusNum + p.e.mag * nodeDen) <
    231 * p.high * radiusNum ∧
  250 * ((p.high - p.low + 2 * (p.den + p.b.mag)) * radiusNum +
      2 * p.e.mag * nodeDen) < 231 * (p.high + p.low) * radiusNum

instance (p : Projected) : Decidable (Passed p) := by unfold Passed; infer_instance

def checkEdge (ij : Node × Node) : Bool := decide (Passed (onEdge ij.1 ij.2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem all_edges : edges.all checkEdge = true := by decide +kernel

theorem edge_valid {i j : Node} (h : Follows i j) : Passed (onEdge i j) := by
  have mem : (i, j) ∈ edges := mem_edges.mpr h
  have hcheck : ∀ e ∈ edges, checkEdge e = true := List.all_eq_true.mp all_edges
  have he : checkEdge (i,j) = true := hcheck (i,j) mem
  exact of_decide_eq_true he

/-- In each raw row all ten pairs are written in increasing endpoint order. -/
def Ordered (o : Output) : Prop :=
  o.y.lo ≤ o.y.hi ∧ o.v.lo ≤ o.v.hi ∧ o.yu.lo ≤ o.yu.hi ∧ o.vu.lo ≤ o.vu.hi ∧
  o.ys.lo ≤ o.ys.hi ∧ o.vs.lo ≤ o.vs.hi ∧ o.Cf.lo ≤ o.Cf.hi ∧ o.Df.lo ≤ o.Df.hi ∧
  o.Cg.lo ≤ o.Cg.hi ∧ o.Dg.lo ≤ o.Dg.hi

instance (o : Output) : Decidable (Ordered o) := by unfold Ordered; infer_instance

theorem output_ordered (i : Node) : Ordered (output i) := by
  have h : (List.finRange 91).all (fun j => decide (Ordered (output j))) = true := by
    decide +kernel
  have he : ∀ j ∈ List.finRange 91, decide (Ordered (output j)) = true :=
    List.all_eq_true.mp h
  exact of_decide_eq_true (he i (List.mem_finRange i))

/-- Arc enclosures add without rounding. -/
def total (p : Output → I) : List Node → I
  | [] => I.point 0
  | i :: is => (p (output i)).add (total p is)

/-- Integer form of the two strict endpoint tests on the square of the ratio. -/
def RatioTest (k : ℕ) (C D : I) : Prop :=
  C.hi < 0 ∧ 0 < D.lo ∧
  (k : ℤ) ^ 2 * (-C.lo) < 10000 ^ 2 * D.lo ∧
  10000 ^ 2 * D.hi < ((k : ℤ) + 1) ^ 2 * (-C.hi)

instance (k : ℕ) (C D : I) : Decidable (RatioTest k C D) := by
  unfold RatioTest
  infer_instance

theorem check_A_f : RatioTest 11711 (total Output.Cf A) (total Output.Df A) := by
  decide +kernel

theorem check_A_g : RatioTest 2115 (total Output.Cg A) (total Output.Dg A) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem check_B_f :
    RatioTest 11733 (total Output.Cf Itinerary.B) (total Output.Df Itinerary.B) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem check_B_g :
    RatioTest 2090 (total Output.Cg Itinerary.B) (total Output.Dg Itinerary.B) := by
  decide +kernel

end Kirchhoff.Certificate.Table
