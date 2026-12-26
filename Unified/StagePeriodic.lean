module

public import Unified.RestoreGates
public import Unified.StageSample
public import Unified.StagePadding
public import Damping.SparseTrace
public import Unified.StageReturnBounds

@[expose] public section

/-!
# Inputs from the moving mark

A return is viewed in the source clock of the new edge. The nominal
period and low crossing are measured there, also for a target of the
next generation. Only the passive comparison near the flight uses a
separate bound, so no periodic crossing is required on that flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Finset Damping.Waits Damping.Arcs
open Damping.Transfer.Modal (relative)
open Forecast (leg)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p (M+1))
    (g : Forecast.Start)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)

def forecastOrbit (s : ℕ) := leg g.b g.P g.Q g.z (c.out M) (s-c.center M)
def forecastParam (s : ℕ) := g.param (c.out M) (s-c.center M)

/-- The ideal two-mode orbit extended by zero to the active set.
The gap bound concerns only the prescribed chart. -/
structure Periodic (a R μ H T m ν w P : ℝ) (ω : Label → ℝ) (ε τ : ℕ → ℝ)
    (f s : ℕ) where
  y : Label → ℝ → ℝ
  u : Label → ℝ → ℝ
  bound : Bounded (activeAt M) (c.forecastParam g s).1 H T 0 0
    (relative a R (M/4) ω) 0 y u
  level : energy (activeAt M) (c.forecastParam g s).1 y u 0 = (c.forecastParam g s).2
  position : y (c.omitted s) 0 = 0
  speed : m ≤ ε s * u (c.omitted s) 0
  crossing : Hit T (τ s) w (ε (s+1)) ν (relative a R (M/4) ω (c.omitted (s+1)))
    (y (c.omitted (s+1))) (u (c.omitted (s+1))) (c.forecastOrbit g s).duration
  chart : ∀ e : Fin (M+1), ∀ i : c.Time e, e.val = M → c.stamp e i = s →
    ∀ k : c.Axis e, ‖φ e i.val (c.forecastParam g s) k -
      (y (c.label e i k) 0,u (c.label e i k) 0)‖ ≤ P * (Loss.modelGap μ f s + (Damping.Waits.freq R a (M/4))⁻¹)
  coeff : ∀ t ∈ Set.Icc 0 (c.forecastOrbit g s).duration,
    stiffness (activeAt M) (c.forecastParam g s).1 y t = (c.forecastOrbit g s).coeff t
  velocity : ∀ t ∈ Set.Icc 0 (c.forecastOrbit g s).duration,
    ∀ i ∈ activeAt M, |u i t| = |Loss.pad (c.forecastOrbit g s).active (c.forecastOrbit g s).v i t|

variable {c g φ} {a R μ H T m ν w P β : ℝ} {ω : Label → ℝ} {ε τ : ℕ → ℝ}
    {f s K : ℕ} {r : Run} {γ : ℝ → ℝ} {x : Loss.New M}

theorem Periodic.reading (b : c.Periodic g φ a R μ H T m ν w P ω ε τ f s)
    (h : c.Sample g a R K (Damping.Sparse.runTrace c β ω γ r) s x) :
    ∀ t ∈ Set.Icc 0 x.p.duration, ∀ i ∈ activeAt M, |b.u i t| = |Loss.modelV x.b x.p x.s i t| := by
  intro t ht i hi
  have ho : x.p = c.forecastOrbit g s := h.orbit
  rw [ho] at ht
  rw [b.velocity t ht i hi,Loss.modelV,ho,Loss.pad]
  split
  · rfl
  · rw [ite_eq_right (disjoint_left.mp x.apart hi)]

end Kirchhoff.Unified.Stage.Restore.Clock
