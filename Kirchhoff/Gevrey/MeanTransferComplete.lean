module

public import Kirchhoff.Gevrey.MeanTransferMeans
public import Kirchhoff.Gevrey.MeanTransferClipped
public import Kirchhoff.Gevrey.StationaryOrbit
public import Kirchhoff.Gevrey.OrbitLocalTaylor
public import Kirchhoff.Gevrey.ArcStabilityOrbit
public import Kirchhoff.Gevrey.OrbitBandNominal

@[expose] public section

/-!
# Uniform far estimates for the physical fixed-energy list

The two choices of scale have different quantifiers. First choose a band
width uniformly in the pattern. At that width the observed return means
have a variation bound that may depend on the pattern. A single threshold
for the initial scale then works for all lengths and all allowed solutions.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Orbit

open Cascade Filter

variable {B : Box} {K : ℕ}

/-- The mean cost on every generation is bounded uniformly in the return counts. -/
theorem eventually_meanVariation (p : Pattern B K) :
    ∃ V ≥ (0:ℝ), ∀ᶠ o in large p, o.MeanVariation V := by
  have htv := (Stationary.local_of_adjacent p (ArcStability.adjacent_stability p)).bounded
  obtain ⟨L,_,hn⟩ := PhysicalBand.nominal_bound p
  obtain ⟨C,hC,ha⟩ := ArcStability.adjacent_stability p L
  exact MeanTransfer.Means.eventually_variation (L := L) htv hn (ha 1 zero_lt_one) hC.le

/-- Both directions on any subinterval of either far component. -/
theorem eventually_far (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, ∀ᶠ o in large p, o.FarBounds := by
  filter_upwards [eventually_far_of_means B] with K hK
  intro p
  obtain ⟨V,hV,hv⟩ := eventually_meanVariation p
  filter_upwards [hK p V hV,hv] with o h h'
  exact h h'

/-- In particular, the outward passive paths cost at most the allowed factor. -/
theorem eventually_clipped_far (B : Box) :
    ∀ᶠ K : ℕ in atTop, ∀ p : Pattern B K, ∀ᶠ J : ℕ in atTop, ∀ o : Orbit p, o.J = J →
      Clipping.FarBounds (w := o.w) K o.transfer (Clipping.farCost B J) := by
  filter_upwards [eventually_far B] with K hK
  exact fun p => eventually_clipping (hK p)

end Kirchhoff.Gevrey.Orbit

#print axioms Kirchhoff.Gevrey.Orbit.eventually_meanVariation
#print axioms Kirchhoff.Gevrey.Orbit.eventually_far
#print axioms Kirchhoff.Gevrey.Orbit.eventually_clipped_far
