module

public import Unified.StageMeasurements
public import Unified.RestoreGates
public import Damping.SparseTrace

@[expose] public section

/-!
# The physical energy update from the common observations

This uses the actual loss of each launched period. In particular,
the continuity premise is supplied by the crossing windows.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Damping.Waits
open Damping.Sparse (runTrace)

variable {σ : Type} {p M K W f : ℕ} [NeZero p] (c : Clock σ p (M+1))
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)
    {a R α μ β E J : ℝ} {V ε T τ w m : ℕ → ℝ}
    {κ : Loss.Compact} {q : Loss.Input} {e : ℕ → ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {old : ℕ → ℝ}
    {v : Passive.Constants} {z : HalfStay.Route}
    {G : Damping.Transfer.Modal.Trace Label}

local notation "b₀" => c.forecastBox g X φ a R α μ κ.leading J E V K old

theorem measured_energy
    (hr : EnergyReady a R α V c.short c.long K W (κ.secondary q a μ) κ.recent)
    (hm : Loss.Moments a R α q.L c.short) (hp : Allowed c.short c.long W c.out)
    (hf : Loss.Parameters β V ω γ M) (ha : a ≤ 6*κ.U) (hμ : 0 < μ)
    {Y : (b₀).box → Run} {A : (b₀).box → Label → ℕ → Op}
    (h : c.Passage a R β ω (dragOf β ω γ) ε T τ w m (fun t : (b₀).box => t.val) Y)
    (hw : c.Windows a R β ω (dragOf β ω γ) T Y)
    (ht : ∀ t, Passive.PreparedTrial v a R α μ V c.short c.long e K W (M+1)
      (runTrace c β ω γ (Y t)) (A t) z)
    (ho : c.traceCharge a R G = old)
    (hx : ∀ t, c.Measurements g κ q a R α μ V K f (runTrace c β ω γ (Y t)) G) :
    Continuous (fun t => energyUpdate E (c.cost a R (dragOf β ω γ) (Y t)) c.N) ∧
    (∀ t, (b₀).EnergyBounds (energyUpdate E (c.cost a R (dragOf β ω γ) (Y t)) c.N)) ∧
    (∀ t (n : Fin c.N), energyUpdate E (c.cost a R (dragOf β ω γ) (Y t)) c.N n.succ =
      energyUpdate E (c.cost a R (dragOf β ω γ) (Y t)) c.N n.castSucc -
        c.cost a R (dragOf β ω γ) (Y t) n.val) := by
  refine c.forecast_energy g X φ (f := f) (F := Measurements.recentSet K M)
    (loss := fun t => c.cost a R (dragOf β ω γ) (Y t)) hr hm hp hf ha hμ
    (fun _ hi => Measurements.recent hi) (h.cost_continuous continuous_subtypeVal hw) ?_
  intro t
  have he := (hx t).energy (ht t)
  rw [ho] at he
  exact he

end Kirchhoff.Unified.Stage.Restore.Clock
