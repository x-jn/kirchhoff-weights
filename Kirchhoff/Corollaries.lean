module

public import Kirchhoff.Blowup
public import Kirchhoff.PDE.Topology
public import Kirchhoff.Extension.Flatten

@[expose] public section

/-!
# Consequences for Dirichlet powers and a smooth bounded law

The first comparison uses the graph of the positive Dirichlet operator.
The second changes the law only above the energy of the same solution.
-/

namespace Kirchhoff

theorem physical_blowup : Dirichlet.PhysicalBlowup :=
  Dirichlet.classicalBlowup_iff_physical.mp classical_blowup

/-- The flattened coefficient is chosen from the solution's energy. -/
theorem bounded_law_blowup : BoundedLawBlowup :=
  boundedLaw_of_classical classical_blowup

end Kirchhoff
