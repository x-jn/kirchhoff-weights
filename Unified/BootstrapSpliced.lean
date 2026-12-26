module

public import Unified.BootstrapThreshold
public import Unified.ForecastTrial

@[expose] public section

/-!
# Model estimates at the common threshold

The preceding physical path and the predicted extension can use
different neighborhoods. The estimates here use half the available
room for the spliced path and leave the other half for the trial.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Damping.Waits Metric
open Forecast (Parameter Prediction Start)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β E A T η C L V κₜ H₀ D v ν : ℝ} {U : ℕ → ℝ}
    {q : Passive.Constants} {g : Start}
    {old : Parameters c.before.m Parameter} {X : Parameters c.m (Forecast.State Label)}

theorem Threshold.spliced
    (h : Threshold a R α μ β E A T η C L V κₜ H₀ q K W U c.short c.long)
    (ho : Previous c a R α β E A T U old)
    (hp : Allowed c.short c.long W c.out)
    (hn : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) (β,E) D (err U R a (M/4)) v ν
      (Forecast.sizes α c.short)) (hν : ν ≤ η/2)
    (hd : max (variation a β E A T) (Forecast.drift g.b.β D) ≤ V)
    (hx : Clock.forecast (c := c) β X = c.spliceParam g old) :
    (∀ e i, Clock.forecast (c := c) β X e i ∈ closedBall (β,E) (η/2)) ∧
    EdgeDrift (Clock.forecast (c := c) β X)
      (pureWeight c.m a R U c.short c.long c.out) V := by
  rw [hx]
  refine ⟨g.parameters_mem c (ho.prior_estimates h.prior hp).1 hn hp ?_,?_⟩
  · intro x hx
    exact mem_closedBall.mpr ((dist_eq_norm _ _).le.trans (hx.trans hν))
  · have hn' : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
        (incoming c.short c.long (M+1)) (β,E) D (err U R a (M/4)) v (η/2)
        (Forecast.sizes α c.short) :=
      ⟨⟨hn.paths.shared,fun i hi => (hn.paths.close i hi).trans hν,
        fun n hv i hi => (hn.paths.near n hv i hi).trans hν,hn.paths.step,hn.paths.total⟩,
        hn.pairs,hn.cost⟩
    intro e i j hij
    exact (ho.drift h.prior hp hn' e i j hij).trans
      (mul_le_mul_of_nonneg_left hd (h.base.radius_pos ..).le)

end Kirchhoff.Unified.Stage.Bootstrap
