module

public import Unified.StageLossTrial
public import Unified.TrialBridge

@[expose] public section

/-!
# Energy update of the signed forecast box

The two readings at the shared node are represented by the same
coordinate. Its center is the cumulative loss of the solved prefix.
The new charge starts at the first step of the appended edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions
open Damping.Waits

variable {σ : Type} {p M K W f : ℕ} [NeZero p] (c : Clock σ p (M+1))
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)
    {a R α μ β E J : ℝ} {V : ℕ → ℝ}
    {κ : Loss.Compact} {q : Loss.Input} {F : Finset ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {old : ℕ → ℝ}

def centerLoss (old : ℕ → ℝ) :=
  Forecast.model old (g.newLoss (c.out M)) (c.center M)

theorem forecast_energy
    (hr : EnergyReady a R α V c.short c.long K W (κ.secondary q a μ) κ.recent)
    (hm : Loss.Moments a R α q.L c.short) (hp : Allowed c.short c.long W c.out)
    (hf : Loss.Parameters β V ω γ M) (ha : a ≤ 6*κ.U) (hμ : 0 < μ)
    (hF : ∀ l ∈ F, M/4 ≤ l+K+2)
    {loss : (c.forecastBox g X φ a R α μ κ.leading J E V K old).box → ℕ → ℝ}
    (hL : ∀ j < c.N, Continuous fun t => loss t j)
    (hx : ∀ t, Loss.ArcData κ q a R α μ β ω γ V c.short c.long c.out K M c.N f F
      (loss t) (c.centerLoss g old)) :
    Continuous (fun t => energyUpdate E (loss t) c.N) ∧
    (∀ t, (c.forecastBox g X φ a R α μ κ.leading J E V K old).EnergyBounds
      (energyUpdate E (loss t) c.N)) ∧
    (∀ t (n : Fin c.N), energyUpdate E (loss t) c.N n.succ =
      energyUpdate E (loss t) c.N n.castSucc - loss t n.val) :=
  Loss.energy_box (b := c.forecastBox g X φ a R α μ κ.leading J E V K old)
    hr hm hp hf ha hμ (c.strict.monotone (Nat.le_succ M)) le_rfl hF
    (energyUpdate_zero E (c.centerLoss g old) c.N)
    (fun n => energyUpdate_succ E (c.centerLoss g old) n) (fun _ => rfl) hL hx

end Kirchhoff.Unified.Stage.Restore.Clock
