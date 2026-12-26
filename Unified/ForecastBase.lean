module

public import Unified.ForecastShot
public import Unified.ForecastTrial
public import Unified.ForecastEmpty
public import Unified.TrialBase
public import Unified.TrialPhysical

@[expose] public section

/-!
# A common trial model from a shot or the empty history

The only analytic information on the old prefix is the active error
estimate and the parameter neighborhood. Both passive sizes and the
sign and energy-root conditions follow from the shot. The common
middle needs the small change between the two parameter readings.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Start

open Cascade (Label)
open Cascade.EdgeTypes (I)
open Cascade.Directions (Pair)
open Stage Stage.Bootstrap Weights.Inverse
open Damping.Waits (incoming)

variable {σ : Type} {p M K W : ℕ} [NeZero p]
    {a R α β μ d T A E D J L B r v η : ℝ} {ω δ : Label → ℝ}
    {q : Passive.Constants} {V : ℕ → ℝ} {Q : Set Parameter}

/-- The new trial over a completed physical shot. -/
theorem shot_box_of_change (c : Restore.Clock σ p (M+1)) (g : Start)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    (y : c.before.Shot a R β α μ E d T ω δ)
    (hb : g.b.old = oldLabels K M) (hβ : g.b.β = β)
    (ht : g.t = terminal c.before β y.ε y.z)
    (hω : ∀ i ∈ Restore.support M, 0 < ω i)
    (hy : NodeBound c.before.m I α (pureWeight c.before.m a R V c.short c.long c.out)
      (y.z.1 - evaluate (c.prefixTable φ) (c.before.parameters β y.ε y.z)) D)
    (hpre : ∀ e i, c.before.parameters β y.ε y.z e i ∈ Q)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hPred : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) (β,E) J r v η (sizes α c.short))
    (hjump : ‖view g.b g.z - parameter (incomingPassive M) β g.t‖ ≤ allowance L 1 * delta α c.short K M)
    (hQ : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q) :
    let X := history c β y.ε y.z
    let loss := c.before.cost a R δ y.r
    c.BoxModel a R α β B D V K (c.forecastBox g X φ a R α μ A q.J E V K loss)
      (g.samples c X E loss) (c.refValues φ) Q := by
  intro X loss
  have hroot := roots y hs.toSchedule hω
  have hn := hroot c.before.N le_rfl
  refine Restore.Clock.forecast_base g X φ (c.before.parameters β y.ε y.z)
    (c.follows_physical φ y.equations.agrees hy) hs u hp hPred hS hA hB hD hL hr hm he
    (g.parameters_mem c hpre hPred hp hQ) ?_ ?_ ?_ ?_
  · exact g.change c ht hn.1 hn.2 hjump
  · exact fun i j hj => history_small c y.equations.agrees y.small β y.ε i j hj.le
  · exact g.physical_models c hb ht y.equations.agrees y.small (energy_history y) hPred hp u φ A q.J
  · exact g.forecast_splice c hb hβ (energy_history y)
      (fun e i => (hroot _ (c.before.stamp_le e i)).1)
      (fun e i => (hroot _ (c.before.stamp_le e i)).2)

/-- For a sufficiently small parameter ball the jump follows from the same radius. -/
theorem shot_box (c : Restore.Clock σ p (M+1)) (g : Start)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    (y : c.before.Shot a R β α μ E d T ω δ)
    (hb : g.b.old = oldLabels K M) (hβ : g.b.β = β)
    (ht : g.t = terminal c.before β y.ε y.z)
    (hω : ∀ i ∈ Restore.support M, 0 < ω i)
    (hy : NodeBound c.before.m I α (pureWeight c.before.m a R V c.short c.long c.out)
      (y.z.1 - evaluate (c.prefixTable φ) (c.before.parameters β y.ε y.z)) D)
    (hpre : ∀ e i, c.before.parameters β y.ε y.z e i ∈ Q)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hPred : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) (β,E) J r v η (sizes α c.short))
    (hjump : ‖view g.b g.z - parameter (incomingPassive M) β g.t‖ ≤ η * delta α c.short K M)
    (hη : η ≤ allowance L 1)
    (hQ : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q) :
    let X := history c β y.ε y.z
    let loss := c.before.cost a R δ y.r
    c.BoxModel a R α β B D V K (c.forecastBox g X φ a R α μ A q.J E V K loss)
      (g.samples c X E loss) (c.refValues φ) Q := by
  exact shot_box_of_change c g φ y hb hβ ht hω hy hpre hs u hp hPred
    (hjump.trans (mul_le_mul_of_nonneg_right hη (delta_pos ..).le))
    hQ hS hA hB hD hL hr hm he

/-- The very first trial uses zero losses and the energy E. -/
theorem empty_box (c : Restore.Clock σ p (0+1)) (g : Start)
    (φ : ∀ e : Fin (0+1), ℤ → Parameter → c.Axis e → Pair)
    (hb : g.b.old = oldLabels K 0) (hβ : g.b.β = β) (ht : g.t = empty E)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hPred : Prediction g.b g.P g.Q g.z (incoming c.short c.long 0) W
      (incoming c.short c.long (0+1)) (β,E) J r v η (sizes α c.short))
    (hQ : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q) :
    c.BoxModel a R α β B D V K (c.forecastBox g 0 φ a R α μ A q.J E V K 0)
      (g.samples c 0 E 0) (c.refValues φ) Q := by
  let oldQ : Parameters c.before.m Parameter := fun e => Fin.elim0 e
  have hn : ∀ e i, oldQ e i ∈ Q := fun e => Fin.elim0 e
  refine Restore.Clock.forecast_base g 0 φ oldQ (c.follows_empty 0 φ oldQ a R α D V)
    hs u hp hPred hS hA hB hD hL hr hm he (g.parameters_mem c hn hPred hp hQ)
    ?_ ?_ (g.empty_models c hb ht hPred hp u φ A q.J) (g.empty_splice c hb hβ E oldQ)
  · intro e he'
    omega
  · exact fun _ _ hj => (Nat.not_lt_zero _ hj).elim

end Kirchhoff.Unified.Forecast.Start
