module

public import Unified.ForecastPrepared
public import Unified.ForecastShot
public import Unified.BootstrapClock
public import Unified.BootstrapScale

@[expose] public section

/-!
# The prediction input on the physical induction state

A completed shot and the same observations used by the passive
solver suffice. The bound at the removal node comes from the
active estimate on the shot, and the cost from the stopped
coefficient window.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Directions Stage Stage.Bootstrap
open Cascade.MarkedFrames (Block)
open Cascade.EdgeTypes (I S)
open Weights.Inverse
open Damping.Sparse (runTrace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Restore.Clock σ p (M+1)}
    {a R α β μ E G D d T A η L : ℝ} {U : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {q : Passive.Constants} {Q : Set Parameter}

theorem removal_bound {z : c.Path} {ε : ℕ → ℝ} {Y : Reference c.m S Parameter}
    (hs : Bootstrap.Scale a R α μ L 1 D U c.short c.long) (hD : 0 ≤ D)
    (hy : NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
      (z.1 - evaluate Y (c.parameters β ε z)) D)
    (hq : ∀ e i, c.parameters β ε z e i ∈ Q)
    (he : ExternalSize Y I α (A-1) Q) (b : c.Slot) (hb : b.future = true) :
    ‖b.active z.1‖ ≤ A * Real.exp (-α * (Damping.Waits.incoming c.short c.long (b.edge.val+1):ℝ)) := by
  have h₀ := exterior_size (H := A) hy
    (fun _ _ => hs.control hD _ _) (e := b.edge) (i := b.time) (j := b.pair)
  have h₁ : Cascade.Wiring.external I (c.m.kind b.edge) b.pair = true := by
    simp only [Cascade.Wiring.external,decide_eq_true_eq]
    exact b.external
  simp only [Cascade.UniformInverse.Profile.weight,Cascade.UniformInverse.Profile.exponent,
    h₁,ite_true] at h₀
  have h := h₀ (he b.edge b.time b.pair b.external _ (hq _ _))
  rw [b.future_distance hb] at h
  exact h

variable {route : Cascade.HalfStay.Route}
    {P P' : Cascade.Trial.Active.Periods (S (p := p) (σ := σ))}
    {Y : c.State} {F : Reference c.m S Parameter} {e : ℕ → ℕ}

theorem shot_input (y : c.Shot a R β α μ E d T ω (fun i => √β * γ (ω i)))
    (u : Passive.PreparedTrial q a R α μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ y.r) (transfers c a R β ω γ y.r) route)
    (hclock : c.out = Weights.Phase.outgoing c.short c.long e)
    (hline : OnLines c.m I P P' (c.bandProducts e K (transfers c a R β ω γ y.r)) Y y.z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (P' k j))
    (hp : ∀ b : c.Slot, b.future = false →
      route.U (c.slotLabel b) (Cascade.introEdge (c.slotLabel b)) = ofPairOp (P (c.m.kind b.edge) b.pair))
    (hf : ∀ b : c.Slot, b.future = true →
      route.U (c.slotLabel b) (Cascade.removeEdge (c.slotLabel b)+1) =
        ofPairOp (P' (c.m.kind b.edge) b.pair))
    (hs : Bootstrap.Scale a R α μ L 1 D U c.short c.long) (hD : 0 ≤ D)
    (hy : NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
      (y.z.1 - evaluate F (c.parameters β y.ε y.z)) D)
    (hq : ∀ e i, c.parameters β y.ε y.z e i ∈ Q)
    (he : ExternalSize F I α (q.E-1) Q)
    (hc : c.Controls a R β A U ω (fun i => √β * γ (ω i)) y.r) :
    Input q a R α β E (4 * Damping.Arcs.ceiling A * T) U c.short c.long ω γ c.out K W (M+1)
      (c.cost a R (fun i => √β * γ (ω i)) y.r) (terminal c β y.ε y.z) :=
  prepared u hclock y.equations hline hl hr y.ε y.first y.small
    (hc.cost_le (fun j hj => (y.duration j hj).2))
    (fun b hb _ => removal_bound hs hD hy hq he b hb)
    (c.reading_of_products hl hr hp hf)

end Kirchhoff.Unified.Forecast
