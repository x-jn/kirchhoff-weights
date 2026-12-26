module

public import Weights.CutJointFamily
public import Weights.CutOpenTimes

@[expose] public section

/-!
# The passive test at fixed stiffness and energy

The fixed slice is used for the nominal chain of perturbed frequencies.
-/

noncomputable section

namespace Kirchhoff.Weights.CutOpen

open Filter Topology Modal Modal.Mark Hyperbolic Cascade BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {β E μ C K ρ : ℝ} {h : ι → ℝ} {x : (ι → ℝ) → ℤ →ᵇ Coords r}
    {l u : Coords r}

/-- Joint openness in all active frequencies and the passive frequency.
No rates for neighboring heteroclinics enter the proof. -/
theorem family (hx : ContinuousAt x h)
    (ho : ∀ᶠ f in 𝓝 h, b.Orbit (Cut.params β E f) (x f))
    (hc : b.Continued μ C K (Cut.params β E h) (x h) l u) (hμ : 0 < μ)
    (ht : 2 < |tr (passiveTransfer β h (start (Cut.params β E h,l)) ρ
      (b.time 0 (Cut.params β E h,l)))|)
    (hu : 2 < |tr (passiveTransfer β h (start (b.target (Cut.params β E h,u))) ρ
      (b.time 2 (Cut.params β E h,u)))|)
    (hn : NoPassiveDecay β h (Cut.initial β E h (x h)) ρ) :
    ∀ᶠ a : (ι → ℝ) × ℝ in 𝓝 (h,ρ),
      NoPassiveDecay β a.1 (Cut.initial β E a.1 (x a.1)) a.2 :=
  CutJoint.family (Q := Cut.params β E) (continuousAt_const.prodMk continuousAt_id)
    hx ho hc hμ ht hu hn

end Kirchhoff.Weights.CutOpen
