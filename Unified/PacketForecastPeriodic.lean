module

public import Unified.StagePeriodic

@[expose] public section

/-! # Periodic source or target orbit at a specified packet parameter -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Finset Damping.Waits Damping.Arcs
open Damping.Transfer.Modal (relative)
open Forecast (leg)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p (M+1))
    (q : Forecast.Parameter) (o : Forecast.Orbit Label)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)

/-- The ideal two-mode orbit extended by zero to the active set.
The gap bound concerns only the prescribed chart. -/
structure PacketPeriodic (a R μ H T m ν w P : ℝ) (ω : Label → ℝ) (ε τ : ℕ → ℝ)
    (f s : ℕ) where
  y : Label → ℝ → ℝ
  u : Label → ℝ → ℝ
  bound : Bounded (activeAt M) q.1 H T 0 0
    (relative a R (M/4) ω) 0 y u
  level : energy (activeAt M) q.1 y u 0 = q.2
  position : y (c.omitted s) 0 = 0
  speed : m ≤ ε s * u (c.omitted s) 0
  crossing : Hit T (τ s) w (ε (s+1)) ν (relative a R (M/4) ω (c.omitted (s+1)))
    (y (c.omitted (s+1))) (u (c.omitted (s+1))) o.duration
  chart : ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
    ∀ k : c.Axis e, ‖φ e i.val q k -
      (y (c.label e i k) 0,u (c.label e i k) 0)‖ ≤ P * (Loss.modelGap μ f s + (Damping.Waits.freq R a (M/4))⁻¹)
  coeff : ∀ t ∈ Set.Icc 0 o.duration,
    stiffness (activeAt M) q.1 y t = o.coeff t
  velocity : ∀ t ∈ Set.Icc 0 o.duration,
    ∀ i ∈ activeAt M, |u i t| = |Loss.pad o.active o.v i t|


end Kirchhoff.Unified.Stage.Restore.Clock
