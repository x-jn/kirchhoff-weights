module

public import Kirchhoff.Gevrey.MeanTransferOrbit
public import Kirchhoff.Gevrey.ClippingPattern

@[expose] public section

/-!
# Restricting arbitrary far transfers to the outer marks used by the caps
-/

noncomputable section

namespace Kirchhoff.Gevrey.Orbit

open Cascade Trial Filter Gluing

variable {B : Box} {K : ℕ} {p : Pattern B K} {o : Orbit p}

/-- Specialize the signed estimate to the outward paths in the clipping argument. -/
theorem FarBounds.clipping (ho : o.FarBounds) :
    Clipping.FarBounds (w := o.w) K o.transfer
      (fun j => Real.exp (B.ξ * B.H o.J j)) := by
  intro s i hi hs
  obtain ⟨hb,hf⟩ := Clipping.outside_band hi hs
  exact ho i (bandEnd K s i) (stamp s) hb (stamp_le s) hf

/-- The same estimate for a whole family of trials at one common threshold. -/
theorem eventually_clipping (ho : ∀ᶠ o in large p, o.FarBounds) :
    ∀ᶠ J : ℕ in atTop, ∀ o : Orbit p, o.J = J →
      Clipping.FarBounds (w := o.w) K o.transfer (Clipping.farCost B J) := by
  filter_upwards [eventually_iff.mp ho] with J hJ o he
  subst J
  exact (hJ o rfl).clipping

end Kirchhoff.Gevrey.Orbit

#print axioms Kirchhoff.Gevrey.Orbit.FarBounds.clipping
#print axioms Kirchhoff.Gevrey.Orbit.eventually_clipping
