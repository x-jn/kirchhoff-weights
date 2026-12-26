module

public import Unified.ForecastReadings
public import Unified.ForecastModels
public import Unified.TrialModel

@[expose] public section

/-! # The empty prefix, without any prior path or sign conditions -/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Start

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits
open Damping.Extension (update)

variable {σ : Type} {p K W : ℕ} [NeZero p] (c : Restore.Clock σ p (0+1))
    (g : Start) {a R α β μ E D r V η : ℝ}
    {q : Passive.Constants} {U : ℕ → ℝ} {q₀ : Parameter}

theorem empty_splice (hb : g.b.old = oldLabels K 0) (hβ : g.b.β = β)
    (E : ℝ) (oldQ : Bootstrap.Parameters c.before.m Parameter) :
    Restore.Clock.forecast (c := c) β (g.samples c 0 E 0) = c.spliceParam g oldQ := by
  funext e i
  unfold Restore.Clock.forecast samples Restore.Clock.spliceParam
  have hn : ¬ e.val < 0 := Nat.not_lt_zero _
  have hpass : Restore.passive (0+1) e.val = Restore.passive (0+1) 0 := by
    rw [show e.val = 0 by omega]
  rw [ite_eq_right hn,dite_eq_right hn,hpass,← hβ]
  exact g.param_eq hb _ _

theorem empty_models (hb : g.b.old = oldLabels K 0) (ht : g.t = empty E)
    (hPred : Prediction g.b g.P g.Q g.z (incoming c.short c.long 0) W
      (incoming c.short c.long (0+1)) q₀ D r V η (sizes α c.short))
    (hp : Allowed c.short c.long W c.out)
    (u : Passive.Uniform q a R α μ U c.short c.long K W)
    (φ : ∀ e : Fin (0+1), ℤ → Parameter → c.Axis e → Pair) (A J : ℝ) :
    Restore.Clock.Models (c := c)
      (c.forecastBox g 0 φ a R α μ A J E U K 0)
      (g.samples c 0 E 0) α K := by
  refine g.models c _ _ _ hb ?_ ?_ ?_ ?_ rfl rfl
  · intro l _
    rw [ht]
    rfl
  · rw [ht]
    exact (Damping.Extension.update_zero E 0).symm
  · intro e he
    exact (Nat.not_lt_zero _ he).elim
  · refine fun d v => g.centerZ_size c 0 hPred hp u d v ?_
    exact fun hv => (Nat.not_lt_zero _ hv).elim

end Kirchhoff.Unified.Forecast.Start
