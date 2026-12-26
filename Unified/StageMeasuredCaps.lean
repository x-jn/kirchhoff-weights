module

public import Unified.StageForecastAll
public import Unified.StageMeasurements

@[expose] public section

/-!
# Both sides of every passive slot from the common observations

A solved prefix is used only for slots well before the new clock.
The new discrepancy is the one used in the energy estimate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Cascade.EdgeTypes
open Cascade.Trial.Active (Periods)
open Damping.Waits Finset
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W f : ℕ} [NeZero p] (c : Clock σ p (M+1))
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)
    {a R α μ D E r v η : ℝ} {κ : Loss.Compact} {l : Loss.Input} {V : ℕ → ℝ}
    {q : Passive.Constants} {e : ℕ → ℕ} {q₀ : Forecast.Parameter}
    {G : Trace Label} {U : Label → ℕ → Op} {z : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))} {old : ℕ → ℝ}

theorem measured_caps
    (hw : Allowed c.short c.long W c.out)
    (uniform : Passive.Uniform q a R α μ V c.short c.long K W)
    (u : 0 < M → Passive.PreparedTrial q a R α μ V c.short c.long e K W M G U z)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hm : Loss.Moments a R α l.L c.short) (hg : Passive.Gains a l.L q.F q.C l.J (κ.radius a μ) K)
    (hp : Forecast.Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r v η (Forecast.sizes α c.short))
    (hI : g.b.old = Forecast.oldLabels K M)
    (hX : ∀ i ∈ g.b.old, X i (c.center M) = g.t.z i)
    (hP : 1 ≤ q.P) (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hy : ∀ b : c.Slot, ‖b.active (g.centerY c (c.prefixValues X) φ)‖ ≤ q.E*b.factor α)
    (hz : ∀ b : c.Slot, ∀ j : b.Local c.N, b.index j < c.center M →
      ‖X (c.slotLabel b) (b.index j)‖ ≤ cutoff α c.short (c.slotLabel b).1)
    (hl : ∀ k j, MarkedFrames.Block (P k j)) (hr : ∀ k j, MarkedFrames.Block (Q k j))
    {F : (c.forecastBox g X φ a R α μ κ.leading q.J E V K old).box → Trace Label}
    {A : (c.forecastBox g X φ a R α μ κ.leading q.J E V K old).box → Label → ℕ → Op}
    {B : (c.forecastBox g X φ a R α μ κ.leading q.J E V K old).box → Weights.Inverse.Bands c.m S}
    {Y : (c.forecastBox g X φ a R α μ κ.leading q.J E V K old).box → c.State}
    (ht : ∀ t, Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) (F t) (A t) z)
    (hb : ∀ t (b : c.Slot), c.Reading e K (A t) z b (b.product (B t)) (b.vector P Q))
    (hs : ∀ t (b : c.Slot), (c.slotLabel b).1+K+3 ≤ M/4 →
      c.Solved X a R e K (F t) G U b (b.vector P Q))
    (ha : q.envelopeA = κ.A) (hd : q.envelopeB = l.D)
    (hβ : ∀ t, 0 ≤ (F t).base) (hL : ∀ t, (ht t).B ≤ l.L)
    (hC : ∀ t, 2 * Passive.price κ.U κ.T * (ht t).B ≤ q.L)
    (hx : ∀ t, c.Measurements g κ l a R α μ V K f (F t) G) :
    SwitchBox.Caps (c.forecastBox g X φ a R α μ κ.leading q.J E V K old) P Q B Y
      (fun t b => A t (c.slotLabel b)) (fun t b => c.slotExponent a R (F t) b) := by
  refine c.forecast_caps_all g X φ (f := f) hw uniform u he hm hg hp hI hX hP hS
    hy hz hl hr ht hb hs ?_ ?_
  · intro t b hfar
    exact (hx t).old_arcs (ht t) he (u (by omega)) (hβ t) (hL t) b hfar
  · intro t b _ _
    exact (hx t).matrix (ht t) he (hC t) ha hd b

end Kirchhoff.Unified.Stage.Restore.Clock
