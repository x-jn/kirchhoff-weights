module

public import Unified.ForecastSource
public import Damping.SparseReading
public import Damping.SparseTrace

@[expose] public section

/-!
# Recovering the prediction input from prepared physical bands

Only the readout on the old future band is needed for a retained mode.
In particular the transfer, exponent, displacement and duration here are
the ones from the completed run, prior to choosing the next wait.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Cascade.Directions Stage
open Cascade.MarkedFrames (Block)
open Cascade.EdgeTypes (I S)
open Weights.Phase (futureStart futureStop futureDivisors future_order middle_strict)
open Damping.Sparse (runTrace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Restore.Clock σ p (M+1)}
    {a R α μ β G E : ℝ} {ω : Label → ℝ} {z : c.Path} {r : Restore.Run}
    {q : Passive.Constants} {U : ℕ → ℝ} {γ : ℝ → ℝ} {route : HalfStay.Route}
    {P Q : Cascade.Trial.Active.Periods (S (p := p) (σ := σ))}
    {Y : c.State} {A : Weights.Inverse.Bands c.m S} {e : ℕ → ℕ}

def transfers (c : Restore.Clock σ p (M+1)) (a R β : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ)
    (r : Restore.Run) : Label → ℕ → Op :=
  c.reduced a R β ω (fun i => √β * γ (ω i)) r

theorem prepared (u : Passive.PreparedTrial q a R α μ U c.short c.long e K W (M+1)
      (runTrace c β ω γ r) (transfers c a R β ω γ r) route)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (h : c.Equations a R β ω (fun i => √β * γ (ω i)) z r)
    (hline : Weights.Inverse.OnLines c.m I P Q A Y z.1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (ε : ℕ → ℝ) (h₀ : z.2.2 0 = E) (hs : c.Small α z)
    (hc : ∀ j < c.N, 0 ≤ c.cost a R (fun i => √β * γ (ω i)) r j ∧
      c.cost a R (fun i => √β * γ (ω i)) r j ≤ G * radius a R U c.short c.long c.out j)
    (hz : ∀ b : c.Slot, b.future = true → c.slotLabel b ∈ oldLabels K (M+1) →
      ‖b.active z.1‖ ≤ q.E * Real.exp (-α * (Damping.Waits.incoming c.short c.long (b.edge.val+1):ℝ)))
    (hb : ∀ b : c.Slot, c.Reading e K (transfers c a R β ω γ r) route b
      (b.product A) (b.vector P Q)) :
    Input q a R α β E G U c.short c.long ω γ c.out K W (M+1)
      (c.cost a R (fun i => √β * γ (ω i)) r) (terminal c β ε z) := by
  have hp : Allowed c.short c.long W c.out := by
    rw [he]
    exact Weights.Phase.common_allowed _ _ u.extra
  refine from_signed_stage h hline hl hr ε h₀ hs u.uniform.damping.toReady.toSchedule
    u.uniform.damping.alpha hp hc hz ?_
  intro b hf _
  have hi := Restore.mem_support.mp (c.slotLabel_mem b)
  have hn : removeEdge (c.slotLabel b)+1 ≤ M+1 := by
    rw [(c.slotLabel_remove b hf).2]
    exact b.edge.isLt
  obtain ⟨hv,hprod⟩ := (hb b).future hf
  have hu := u.future hi hn (hb b).unit hv
  refine ⟨futureStop c.short c.long e K (M+1) (c.slotLabel b),
    futureDivisors route c.short c.long e K (M+1) (transfers c a R β ω γ r) (c.slotLabel b),
    ?_,?_,?_,?_⟩
  · rw [c.future_inner_eq he b hf]
    exact future_order _ _ _ _ hn
  · rw [futureStop,Restore.Clock.N,Restore.Clock.center,he]
    exact (middle_strict ..).monotone (min_le_right _ _)
  · rw [c.future_inner_eq he b hf]
    exact hprod
  · rw [c.future_inner_eq he b hf,Restore.Clock.N,Restore.Clock.center,he]
    exact hu

end Kirchhoff.Unified.Forecast
