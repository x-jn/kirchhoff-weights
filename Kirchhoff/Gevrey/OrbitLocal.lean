module

public import Kirchhoff.Gevrey.OrbitLocalTaylor
public import Kirchhoff.Gevrey.ArcStabilityOrbit

@[expose] public section

/-!
# Local stationarity on physical orbits

The comparison applies to every sufficiently deep pair of consecutive
returns on every sufficiently large active orbit of the fixed pattern.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Stationary

variable {B : Box} {K : ℕ}

/-- The genuine internal return increments have the limiting marked
derivative as linear part, with an arbitrarily small relative error. -/
theorem orbit_local (p : Pattern B K) : Local p :=
  local_of_adjacent p (ArcStability.adjacent_stability p)

#print axioms orbit_local

end Kirchhoff.Gevrey.Stationary
