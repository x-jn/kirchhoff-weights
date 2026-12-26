module

public import Kirchhoff.Gevrey.PhysicalBand
public import Kirchhoff.Gevrey.Orbit

@[expose] public section

/-!
# Input from the return estimates on active orbits

Local comparisons are on the true timestamp. Variation is measured
by distance from a cut in the two orientations.
-/

noncomputable section

namespace Kirchhoff.Gevrey.PhysicalBand

open Cascade Cascade.Directions Cascade.Trial Filter

variable {B : Box} {K : ℕ} {p : Pattern B K}

abbrev observed (o : Orbit p) (i : Mode o.N) (r : ℕ) :=
  half o.w (fun k => o.transfer k i) r

def Cells (p : Pattern B K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ o in Orbit.large p,
    ∀ s t : Node o.N o.w, Step s t → ∀ i : Mode o.N, edge s ∈ bands K i.val →
      ‖ofPairOp (o.transfer (stamp s) i).toContinuousLinearMap -
        BandTransport.cell p.route o.w i.val (edge s) (index s)‖ ≤ ε

def Variation (p : Pattern B K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop, ∀ᶠ o in Orbit.large p,
    ∀ i : Mode o.N, ∀ r : ℕ, r/2 < 4*o.N → r/2 ∈ bands K i.val →
      MovingProduct.variation (observed o i r).A D ((observed o i r).count - D) ≤ ε

structure Regular (p : Pattern B K) : Prop where
  cells : Cells p
  tv : Variation p

end Kirchhoff.Gevrey.PhysicalBand
