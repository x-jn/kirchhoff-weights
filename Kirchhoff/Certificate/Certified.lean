module

public import Kirchhoff.Certificate.Observation
public import Kirchhoff.Certificate.Flights

@[expose] public section

/-! # Physical conclusions from the full table of Taylor flights -/

namespace Kirchhoff.Certificate

open Itinerary Symbolic

/-- Every reported interval contains the indicated quantity for the real ODE. -/
theorem allRows : Symbolic.AllRows := allRows_of_enclosures Flights.all

theorem certified_contraction :
    ∃ γ : ℝ, 0 < γ ∧ γ < 231 / 250 ∧ ∀ i j, Follows i j →
      Valid Section.radius γ (edge Physical.returnMap i j) (scale i j) :=
  strict_rate allRows.raw_bounds

theorem certified_section (σ : ℤ → Word) :
    ∃! a, SectionOrbit Physical.returnMap (labels σ) a :=
  allRows.orbits σ

theorem certified_windows :
    (Table.Window 11711 (allRows.shear .a 0) (allRows.action .a 0) ∧
      Table.Window 2115 (allRows.shear .a 1) (allRows.action .a 1)) ∧
    (Table.Window 11733 (allRows.shear .b 0) (allRows.action .b 0) ∧
      Table.Window 2090 (allRows.shear .b 1) (allRows.action .b 1)) :=
  ⟨allRows.windows_A, allRows.windows_B⟩

end Kirchhoff.Certificate
