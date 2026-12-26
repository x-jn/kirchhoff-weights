module

public import Kirchhoff.Gevrey.OrbitTaylorStep
public import Kirchhoff.Gevrey.OrbitTaylorAligned
public import Kirchhoff.Gevrey.ArcStabilityOrbit

@[expose] public section

/-!
# Two actual orbits at a common variational row

The bound holds for every matched step of every pair of finite orbits
with the same initial scale and integer rounding parameter. Its constants
are independent of both truncations, both waiting arrays and the pair
of orbits. It requires no agreement between their omitted terminal data.
-/

noncomputable section
namespace Kirchhoff.Gevrey.OrbitTaylor

open Filter

/-- Use the stored derivative at the externally selected signed index.
This accommodates both exact alignment and unequal depths in the same
sufficiently deep tail. -/
theorem eventually_control {B : Box} {K : ℕ} (p : Pattern B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧
      ∀ᶠ J : ℕ in atTop, Control p C δ n J :=
  eventually_control_of_stable p (ArcStability.orbit_stability p)

#print axioms eventually_control

end Kirchhoff.Gevrey.OrbitTaylor
