module

public import Unified.PacketArcTrial

@[expose] public section

/-!
# Exact central energies of the measured packet face

The correction enters the stiffness on every flight. Its instantaneous
value supplies the parameter for the central active energy.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Stage.Restore (support)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {H T τ u σ m β t : ℝ} {l : A} {p : Packets D r} {Z : ℝ → Packets D r}
    (a : PacketFace A H T τ u σ m l ν β p Z t)

theorem offset_reading (v : ℝ) :
    a.signal.c v - Damping.Arcs.mass A a.signal.x v =
      (reading ν (retained M A) β (Z v)).1 := by
  rw [reading_fst]
  exact a.offset v

theorem energy_reading (v : ℝ) :
    Damping.Arcs.energy A (reading ν (retained M A) β (Z v)).1
      a.signal.x a.signal.v v = (reading ν (retained M A) β (Z v)).2 := by
  have hx : Damping.Arcs.mass A a.signal.x v = activeX (retained M A) (central (Z v)) :=
    mass_labels a.included (position Z) v
  have hv : Damping.Arcs.mass A a.signal.v v = activeV (retained M A) (central (Z v)) :=
    mass_labels a.included (Weights.Cluster.velocity Z) v
  rw [reading_snd,Damping.Arcs.energy,hx,hv,Damping.Arcs.potential,potential]
  ring

end Kirchhoff.Unified.Arc.PacketFace
