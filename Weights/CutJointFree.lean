module

public import Weights.CutReference
public import Weights.CutJointTrace
public import Weights.CutJointFamily

@[expose] public section

/-!
# Openness of the passive exclusion for the moving reference

The continued cut used here is the same bounded sequence used in the
parameter estimates. The two scalar equation parameters, all active
frequencies and the spectator frequency can move together.
-/

noncomputable section

namespace Kirchhoff.Weights.CutReference

open Filter Metric Modal Modal.Mark Hyperbolic Cascade Cascade.MarkTemplates Cascade.Factors CutAssembly
open scoped Topology

variable {a f g β E ρ : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ} {r : Fin 4} {h : Rates r}
    {m : MovingMarks β E B V y T} {P : Family a f g β E y T r}

theorem Reference.free_near (X : Reference m P h)
    (ht : ∀ d, 2 < m.score a r h d (((β,E),h),ρ))
    (hn : NoPassiveDecay β h (start (((β,E),h),P.x h 0)) ρ) :
    ∀ᶠ s : MovingMarks.Base r × ℝ in 𝓝 (((β,E),h),ρ),
      NoPassiveDecay s.1.1.1 s.1.2 (start (s.1,X.x s.1 0)) s.2 := by
  let p := ((β,E),h)
  have hp : p ∈ closedBall p X.d := mem_closedBall_self X.radius.le
  have hc := X.continued p hp
  obtain ⟨hl,hu,hL,hR⟩ := X.identified p hp
  have ho : ∀ᶠ q in 𝓝 p, P.b.Orbit q (X.x q) :=
    (eventually_mem_set.mpr (closedBall_mem_nhds p X.radius)).mono
      fun q hq => (X.continued q hq).toOrbit
  refine CutJoint.family (Q := id) (ρ := ρ) continuousAt_id
    (X.smooth p hp).1.continuousAt ho hc X.rate ?_ ?_ ?_
  · have hs := ht false
    rw [m.score_native P] at hs
    change 2 < |tr (passiveTransfer β h (start (p,m.left P h p)) ρ
      (P.b.time 0 (p,m.left P h p)))|
    rw [hl,hL]
    exact hs
  · have hs := ht true
    rw [m.score_native P] at hs
    change 2 < |tr (passiveTransfer β h (start (P.b.target (p,m.right P h p))) ρ
      (P.b.time 2 (p,m.right P h p)))|
    rw [hu,hR]
    exact hs
  · change NoPassiveDecay β h (start (p,X.x ((β,E),h) 0)) ρ
    rw [X.initial]
    exact hn

end Kirchhoff.Weights.CutReference
