module

public import Kirchhoff.Gevrey.ComparePassiveFixed
public import Kirchhoff.Gevrey.ComparePassiveRegular
public import Kirchhoff.Gevrey.MovingSpectrumInputs

@[expose] public section

/-!
# Passive feedback estimate on a joint comparison interval

The two orbits may have different final cutoffs. This estimate is uniform
over all their common intervals and all the admissible insertions.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Joint

open Filter ComparePassive

variable {B : Box} {K : ℕ} {b δ : ℝ}

/-- The passive part of the joint norm improves with any positive
factor, with an additive loss of the same factor times the tolerance
at the last common generation. -/
theorem eventually_passive (p : Pattern B K)
    (hp : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ o in Orbit.large p,
      PhysicalBand.Subproducts K o.transfer o.divisors M)
    (hf : ∀ᶠ o in Orbit.large p, o.FarBounds)
    (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < δ) :
    ∀ᶠ z in large p, z.x.Standard b → z.y.Standard b → ∀ D : ℝ, z.Bound D →
      ∀ s, Duhamel.PassiveDiff z.x z.y (z.P.embed s) (z.Q.embed s)
        (δ * B.tol z.J (z.m/4) + δ * D) := by
  obtain ⟨A,hA,hr⟩ := eventually_regular p b hp hf
  obtain ⟨Y,_,hc⟩ := eventually_passive_inputs p
  have hr' := hr (max A Y) (le_max_left ..)
  have hw := eventually_weighted B K hb hb' (hA.trans (le_max_left A Y)) hd
  filter_upwards [(tendsto_x p).eventually hr',(tendsto_y p).eventually hr',
    hc,(tendsto_J p).eventually hw] with z hX hY hcmp hest hx hy D hD s i hi
  have h₁ := hX hx
  have h₂ := hY hy
  rw [z.hx] at h₁
  rw [z.hy] at h₂
  rw [z.hx, add_comm]
  exact hest z.P z.Q hD.nonneg h₁ h₂ (hcmp (le_max_right ..) hD) s i hi

#print axioms eventually_passive

end Kirchhoff.Gevrey.Joint
