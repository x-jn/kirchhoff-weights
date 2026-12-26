module

public import Kirchhoff.Gevrey.ActiveInverseJoint
public import Kirchhoff.Gevrey.JointGap
public import Kirchhoff.Gevrey.JointTransfer
public import Kirchhoff.Gevrey.OrbitBandRegular
public import Kirchhoff.Gevrey.OrbitTaylor

@[expose] public section

/-!
# The active part of the prefix comparison

Combine the estimates on inserted returns and on the displacement at
the artificial end with the true transfer estimates on old bands. The
result is uniform over all pairs of standard orbits.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Cascade Trial Filter

variable {B : Box} {K n : ℕ} {p : Pattern B K} {η C b : ℝ}

theorem eventually_active_control
    (h : ActiveInverse.PhysicalEstimate p η n C) (hC : 0 < C) (hη : 0 < η)
    (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ z in large p, ∀ D : ℝ, z.Bound D →
      z.x.Standard b → z.y.Standard b →
      ∀ s, ∀ i : Mode z.L, i.val ∈ activeAt (edge s) →
        ‖z.left s i - z.right s i‖ ≤ A * B.tol z.J (z.m/4) + D/4 := by
  obtain ⟨d,hd,hu⟩ := eventually_active_inverse h hC hη hb hb' (PhysicalBand.regular_pattern p)
  obtain ⟨E,hE,htransfer⟩ := eventually_transfer p (OrbitTaylor.eventually_control p)
  obtain ⟨M,hM,hdefects⟩ := eventually_defects p hd
  obtain ⟨A,hA,ha⟩ := hu M E hM (zero_le_one.trans hE)
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,htransfer,hdefects] with z hu he hf D hD hs hs'
  obtain ⟨hr,hT⟩ := hf D hD
  exact hu D hD.nonneg hs hs' (he D hD).matched hr hT

#print axioms eventually_active_control

end Kirchhoff.Gevrey.Joint
