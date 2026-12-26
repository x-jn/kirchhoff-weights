module

public import Unified.StageMeasuredEnergy
public import Unified.StageRunData

@[expose] public section

/-!
# The measured physical cost on a forecast box

The same outgoing solution supplies the windows and the updated
energy. On a preceding shot the charge is definitionally the cost
on the shorter list of modes.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions
open Damping.Sparse (runTrace FrequencyBox)

variable {σ : Type} {p M K W f : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {g : Forecast.Start} {X : Label → ℕ → Pair}
    {φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair}
    {a R α μ β E J A L H : ℝ} {V ε T τ w m : ℕ → ℝ}
    {κ : Loss.Compact} {j : Loss.Input} {e : ℕ → ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {old : ℕ → ℝ}
    {q : Passive.Constants} {z : HalfStay.Route} {η : ℕ → Label → ℝ}
    {G : Damping.Transfer.Modal.Trace Label}

local notation "box₀" => c.forecastBox g X φ a R α μ κ.leading J E V K old
local notation "δ₁" => dragOf β ω γ

theorem Paired.measured_energy_bounds {runs : (box₀).box → Run}
    (h : c.Paired a R β H E ω δ₁ η V ε T τ w m (fun t : (box₀).box => t.val) runs)
    (hr : EnergyReady a R α V c.short c.long K W (κ.secondary j a μ) κ.recent)
    (hm : Loss.Moments a R α j.L c.short) (hp : Allowed c.short c.long W c.out)
    (hf : FrequencyBox a R β A L H ω γ V c.short c.long) (ha : a ≤ 6*κ.U) (hμ : 0 < μ)
    (ht : ∀ t, Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1)
      (runTrace c β ω γ (runs t)) (c.reduced a R β ω δ₁ (runs t)) z)
    (ho : c.traceCharge a R G = old)
    (hx : ∀ t, c.Measurements g κ j a R α μ V K f (runTrace c β ω γ (runs t)) G) :
    ∀ t, (box₀).EnergyBounds (energyUpdate E (c.cost a R δ₁ (runs t)) c.N) :=
  (c.measured_energy g X φ hr hm hp (expanded_parameters (c := c) (hf.boxes (M+1) M))
    ha hμ h.toPassage (h.windows hf) ht ho hx).2.1

end Kirchhoff.Unified.Stage.Restore.Clock
