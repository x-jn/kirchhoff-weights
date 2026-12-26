module

public import Kirchhoff.Certificate.Timeline
public import Kirchhoff.Certificate.Symbolic

@[expose] public section

/-! # Observation of the actual return from certified Taylor enclosures -/

namespace Kirchhoff.Certificate

theorem Timeline.Encloses.observe {i : Fin 91} (p : Timeline.Encloses i)
    (z : Symbolic.Plane) (hz : Section.InBox i true z.1 z.2) :
    ∃ t₀ t, EventBox.IsReturn (Physical.trace i (Section.center i)) t₀ ∧
      EventBox.IsReturn (Physical.trace i z) t ∧
      EventBox.OutputMem (Table.output i) (Physical.trace i z 0)
        (Physical.trace i (Section.center i) t₀) (Physical.trace i z t) :=
  p hz (Section.orbit_equations i (Section.center i).1 (Section.center i).2 false)
    (Section.state_orbit_zero i _ _) (Section.orbit_equations i z.1 z.2 true)
    (Section.state_orbit_zero i _ _)

theorem allRows_of_enclosures (h : ∀ i, Timeline.Encloses i) : Symbolic.AllRows :=
  fun i => Timeline.Encloses.observe (h i)

end Kirchhoff.Certificate
