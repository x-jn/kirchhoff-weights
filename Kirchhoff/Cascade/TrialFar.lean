module

public import Kirchhoff.Cascade.FarMatching
public import Kirchhoff.Cascade.TrialArcBounds
public import Kirchhoff.Cascade.TrialJump

@[expose] public section

/-!
# Combining the active correction and the passive estimates

All hypotheses refer to the same trial table, the same correction and the
same stopping times. In particular the matrices that select the endpoints
are exactly the ones used in the passive propagation.
-/

noncomputable section

namespace Kirchhoff.Cascade.TrialArc

open Trial Set
open Gluing (Pair)

variable {N K J : ℕ} {w : ℕ → ℕ} {x y : Table N w Pair} {D : Data N w Pair}
    {β E H m ν l u v r M L κ : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {η : ∀ s : Node N w, ↥(activeModes s) → ℝ}
    {τ time : Table N w Pair → Node N w → ℝ}

/-- The hypotheses for the far-frequency estimates hold before matching. -/
theorem trialBounds (hx : x ∈ D.box) (hy : ActiveBounds D y)
    (hα : 0 ≤ D.α) (hκ : 0 ≤ κ) (hδ : D.δ = δ κ J)
    (hl : 0 ≤ l) (hv : 0 < v)
    (hb : ∀ s, Bounds β E H m u ν (δ κ J (gen s)^2) ω σ x s (η s))
    (hf : ∀ s t, Step s t → Flight β E H u m ν v r (δ κ J (gen s)^2)
      l u ω σ x s t (η s) (τ x s) (time x s))
    (hc : ∀ s t, Step s t → BoundedCorrection L s t x y (localArc β E ω σ x s (time x s)))
    (hband : Far.Boundary K M (trialTransfer β E ω σ time x) y) :
    Far.TrialBounds β E H l u (jumpFactor β E L) M κ K J ω σ D time x y := by
  refine ⟨hy, hband, fun s t h => (hf s t h).stepControl hv (hc s t h).correction,
    fun s _ _ => (hb s).control, ?_⟩
  intro s t st
  exact (hc s t st).jump hx hy hα hκ hδ st (hb s).estimates (hb t).estimates
    (Icc_subset_Icc hl le_rfl (hf s t st).duration) (hf s t st).zero

end Kirchhoff.Cascade.TrialArc
