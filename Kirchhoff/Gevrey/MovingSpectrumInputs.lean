module

public import Kirchhoff.Gevrey.MovingSpectrumJoint
public import Kirchhoff.Gevrey.JointTransfer
public import Kirchhoff.Gevrey.OrbitTaylor

@[expose] public section

/-!
# Uniform comparison on the joint orbit filter

The constants are independent of both waiting tables and both cutoffs.
In particular the common constant may be increased to accommodate the
single-orbit bounds used by the passive propagation estimate.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Joint

open Filter

theorem eventually_passive_inputs {B : Box} {K : ℕ} (p : Pattern B K) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ᶠ z in large p, ∀ {X D : ℝ}, Y ≤ X → z.Bound D →
      ComparePassive.Compare B K X D z.P z.Q (ComparePassive.row z.x) (ComparePassive.row z.y) := by
  obtain ⟨C,hC,ht⟩ := eventually_transfer p (OrbitTaylor.eventually_control p)
  obtain ⟨Y,hY,hc⟩ := eventually_comparePassive p hC
  refine ⟨Y,hY,?_⟩
  filter_upwards [ht,hc] with z htrans hcomp X D hX hD
  exact hcomp hX hD (htrans D hD)

#print axioms MovingSpectrum.elliptic_box
#print axioms MovingSpectrum.hyperbolic_box
#print axioms MovingSpectrum.root_limit
#print axioms MovingSpectrum.turn_adj
#print axioms MovingSpectrum.continuous_abs_root
#print axioms MovingSpectrum.samples_uniform
#print axioms MovingSpectrum.tails_uniform
#print axioms MovingSpectrum.endpoint_close
#print axioms eventually_passive_inputs

end Kirchhoff.Gevrey.Joint
