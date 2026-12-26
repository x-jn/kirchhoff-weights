module

public import Kirchhoff.Cascade.FarParameters
public import Kirchhoff.Cascade.TrialFar

@[expose] public section

/-!
# Active solution and passive propagation at a specified width

The only boundary rows in the active equations are the ones computed from
the actual trial transfers. The estimate on their distance to the limiting
rows enters the active inverse. The propagation estimate then uses the same
lines without any additional choice of trial matrices.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

open Trial Set
open Gluing (Pair)

variable {N J K S : ℕ} {w : ℕ → ℕ} {β E a α κ L U l u m v r D₀ η M : ℝ}
  {Ω : Label → ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ} {d : Data N w Pair}
  {τ time : Table N w Pair → Node N w → ℝ} {e : Node N w → Mode N → Directions.Plane}

/-- The input and output of the active linear solve. The row comparison
is imposed only at a physical external endpoint. -/
def ActiveSolve (β E a κ L U l u m v r D₀ η : ℝ) (K J : ℕ) (Ω : Label → ℝ)
    (ω : Mode N → ℝ) (σ : ℕ → ℝ) (d : Data N w Pair)
    (τ : Table N w Pair → Node N w → ℝ) (e : Node N w → Mode N → Directions.Plane) : Prop :=
  ∀ time : Table N w Pair → Node N w → ℝ,
    (∀ s t, Step s t → ContinuousOn (fun x => time x s) d.box) →
    Flights β E a κ L U l u m v r J Ω ω σ d τ time →
    (∀ x ∈ d.box, ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) →
      ‖boundaryRow K (trialTransfer β E ω σ time x) s i (e s i) - normal 1 (e s i)‖ ≤ η) →
    ∃ c : Table N w Pair → Table N w Pair, ContinuousOn c d.box ∧
      ∀ x ∈ d.box, ActiveBounds d (c x) ∧ Selected K (trialTransfer β E ω σ time x) e (c x) ∧
        ∀ s t, Step s t → TrialArc.BoundedCorrection D₀ s t x (c x)
          (localArc β E ω σ x s (time x s))

theorem ActiveSolve.exists_trialBounds
    (h : ActiveSolve β E a κ L U l u m v r D₀ η K J Ω ω σ d τ e)
    (hα : 0 ≤ d.α) (hκ : 0 ≤ κ) (hδ : d.δ = δ κ J) (hl : 0 ≤ l) (hv : 0 < v)
    (he : ∀ s i, ‖e s i‖ = 1) (hb : ArcEstimates β E a κ L U u m J Ω ω σ d)
    (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) d.box)
    (hf : Flights β E a κ L U l u m v r J Ω ω σ d τ time)
    (hband : ∀ x ∈ d.box, BandCost K (trialTransfer β E ω σ time x) e M ∧
      ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) → i.val ∉ supportAt (chart s) →
        ‖boundaryRow K (trialTransfer β E ω σ time x) s i (e s i) - normal 1 (e s i)‖ ≤ η) :
    ∃ c : Table N w Pair → Table N w Pair, ContinuousOn c d.box ∧
      ∀ x ∈ d.box, TrialBounds β E (activeMax a U) l u (TrialArc.jumpFactor β E D₀)
        M κ K J ω σ d time x (c x) := by
  obtain ⟨c,hc,hout⟩ := h time ht hf (fun x hx => (hband x hx).2)
  refine ⟨c,hc,?_⟩
  intro x hx
  obtain ⟨ha,hs,hc'⟩ := hout x hx
  exact TrialArc.trialBounds hx ha hα hκ hδ hl hv (hb x hx) (hf x hx) hc'
    ⟨e,he,hs,(hband x hx).1⟩

end Kirchhoff.Cascade.Far
