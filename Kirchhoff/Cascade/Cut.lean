module

public import Kirchhoff.Dynamics.MarkReturn
public import Kirchhoff.Slow.InversePersistence

@[expose] public section

/-!
# A connection cut on two different physical sections

Use one space of retained pairs throughout an edge. A linear isomorphism
expresses the target coordinates in this space. It need not identify the
two omitted modes. The middle flight has index zero, so that its initial and
terminal states have indices zero and one.
-/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped ContDiff Topology

namespace Kirchhoff.Cascade

open Modal Modal.Mark

/-- Three local event maps. Their windows distinguish entire periods from
other positive crossings of the same oscillator. -/
structure Cut {ι : Type} [Fintype ι] [DecidableEq ι] (r k : ι) where
  left : Branch r r
  fly : Branch r k
  right : Branch k k
  frame : Coords k ≃L[ℝ] Coords r

namespace Cut

open Slow.Continuation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} (b : Cut r k)

abbrev Base (ι : Type) := (ℝ × ℝ) × (ι → ℝ)

/-- Common order of the two scalar parameters followed by the frequencies. -/
def params (β E : ℝ) (h : ι → ℝ) : Base ι := ((β,E),h)

def tag (n : ℤ) : Fin 3 := if n < 0 then 0 else if n = 0 then 1 else 2

def target (x : Params r) : Params k := (x.1, b.frame.symm x.2)

def domain : Fin 3 → Set (Params r)
  | 0 => b.left.source
  | 1 => b.fly.source
  | _ => b.target ⁻¹' b.right.source

def time : Fin 3 → Params r → ℝ
  | 0 => b.left.time
  | 1 => b.fly.time
  | _ => b.right.time ∘ b.target

def map : Fin 3 → Params r → Coords r
  | 0 => b.left.map
  | 1 => b.frame ∘ b.fly.map
  | _ => b.frame ∘ b.right.map ∘ b.target

def source (j : Fin 3) : Set (Params r) := {p | p ∈ b.domain j ∧ 0 < b.time j p}

abbrev matrix (p : Base ι) (x : ℤ →ᵇ Coords r) :=
  matrices b.map tag p x

/-- Every index uses the specified positive-time branch. -/
structure Orbit (p : Base ι) (x : ℤ →ᵇ Coords r) : Prop where
  mem : ∀ n, (p,x n) ∈ b.source (tag n)
  step : ∀ n, x (n+1) = b.map (tag n) (p,x n)

/-- At a marked orbit use the same full period as on the adjoining tail. -/
structure Fixed (j : Fin 3) (p : Base ι) (y : Coords r) : Prop where
  mem : (p,y) ∈ b.source j
  eq : y = b.map j (p,y)

/-- Hypotheses for continuation, imposed only at the nominal parameters. -/
structure Nominal (p : Base ι) (x : ℤ →ᵇ Coords r) (l u : Coords r) : Prop
    extends b.Orbit p x where
  first : b.Fixed 0 p l
  last : b.Fixed 2 p u
  past : Tendsto x atBot (𝓝 l)
  future : Tendsto x atTop (𝓝 u)
  inverse : ∃ K, Bilateral.HasInverse (b.matrix p x) (fun _ => 1) K

end Cut
end Kirchhoff.Cascade
