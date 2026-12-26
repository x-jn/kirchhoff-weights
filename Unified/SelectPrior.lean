module

public import Unified.SelectClock

@[expose] public section

/-!
# Uniform preparation on any stopped old stage

The trajectory may have been obtained by any method. Its own
period comparison and stepwise drift estimates suffice to recover
the half-stay estimates before appending a new edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Modal.Mark
open Stage.Restore (Clock Run)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J Y L C H : ℝ}
    {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {σ : Type}
    {p k K M : ℕ} [NeZero p] [NeZero k] {c : Clock σ k M}
    {z : Param p} {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 ε : ℕ → ℝ} {e : ℕ → ℕ} {w d : Label → ℝ} {γ : ℝ → ℝ} {x : c.Path} {r : Run}

theorem Known.clock_regular
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 c.short c.long B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hc : c.out = Weights.Phase.outgoing c.short c.long e)
    (he : ∀ j, e j ≤ width K)
    (hl : c.Launched a R β w d ε x r) (ht : c.Stopped a R w ε r)
    (hd : ∀ i, d i = Real.sqrt β * γ (w i))
    (hL : 1 ≤ L) (hh : H ≤ L) (hC : 0 ≤ C)
    (hsmall : RoomForPeriods a R D L C (max B F) δ ν K 𝒱 c.long)
    (hold : StoppedPeriods X c w R 𝒱 e r H L C ν) :
    RegularPath (itinerary P (factors z)) c.short c.long e K M
      (c.reduced a R β w d r) b.C b.q (δ/2) :=
  h.old_regular hw he (stepCost_nonneg _ _ _ _ _ hC) hsmall.1
    (h.old_steps hw hL hsmall (hold.toOld hc hl ht hd hh K))

end Kirchhoff.Unified.Select
