module

public import Kirchhoff.Gevrey.ComparePassiveData
public import Kirchhoff.Gevrey.Standard

@[expose] public section

/-!
# Passive comparison observations on a physical orbit
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

variable {p : Pattern B K}

abbrev row (o : Orbit p) : Row o.N o.w :=
  ⟨o.x,o.transfer,o.divisors,o.direction⟩

@[simp] theorem row_read (o : Orbit p) (s : Node o.N o.w) (i : Mode o.N) :
    (row o).read s i.val = o.x s i := (row o).read_mode _ _

end Kirchhoff.Gevrey.ComparePassive
