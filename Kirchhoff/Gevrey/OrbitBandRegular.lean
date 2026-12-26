module

public import Kirchhoff.Gevrey.OrbitBand
public import Kirchhoff.Gevrey.OrbitLocal
public import Kirchhoff.Gevrey.StationaryOrbit

@[expose] public section

/-!
# Uniform estimates for all physical bands of the fixed pattern

The orbit filter leaves the waits, the frequency scale and the level of
truncation free. Both the local comparison and the variation hold before
the clocks or the passive fixed-point equations are selected.
-/

noncomputable section
namespace Kirchhoff.Gevrey.PhysicalBand

variable {B : Box} {K : ℕ}

theorem regular_pattern (p : Pattern B K) : Regular p :=
  regular_of_tv p (Stationary.orbit_local p).tv

#print axioms regular_pattern

end Kirchhoff.Gevrey.PhysicalBand
