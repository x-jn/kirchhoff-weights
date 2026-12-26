module

public import Unified.ForecastOmitted
public import Unified.BootstrapClock
public import Unified.BootstrapDrift
public import Unified.TrialModel
public import Unified.ForecastBounds

@[expose] public section

/-!
# The model parameters used for the next extension

There is no positivity requirement on the preceding stage size. At
stage zero, both conclusions about its parameters follow from the
empty index set.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Cascade Restore Damping.Waits
open Forecast (Parameter Prediction Start)

variable {σ : Type} {p M W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α β E A T η D v : ℝ} {U : ℕ → ℝ}
    {q : Parameters c.before.m Parameter} {g : Start}

def Previous (c : Clock σ p (M+1)) (a R α β E A T : ℝ) (U : ℕ → ℝ)
    (q : Parameters c.before.m Parameter) : Prop :=
  M = 0 ∨ ∃ ω δ ε z r, Dynamics c.before a R α β E A T U ω δ ε z r ∧
    q = c.before.parameters β ε z

theorem Previous.zero (c : Clock σ p 1) (a R α β E A T : ℝ) (U : ℕ → ℝ)
    (q : Parameters c.before.m Parameter) :
    Previous c a R α β E A T U q := Or.inl rfl

theorem Previous.prior_estimates (h : Previous c a R α β E A T U q)
    (hs : PhysicalScale a R α β E A T η W U c.short c.long)
    (hp : Allowed c.short c.long W c.out) :
    (∀ e i, q e i ∈ Metric.closedBall (β,E) η) ∧
    EdgeDrift q (pureWeight c.before.m a R U c.short c.long c.out)
      (variation a β E A T) := by
  rcases h with h | ⟨ω,δ,ε,z,r,hd,rfl⟩
  · subst M
    exact ⟨fun e => Fin.elim0 e,fun e => Fin.elim0 e⟩
  obtain ⟨_,hq,_,hD⟩ := hd.estimates hs hp
  exact ⟨hq,hD⟩

theorem Previous.drift (h : Previous c a R α β E A T U q)
    (hs : PhysicalScale a R α β E A T η W U c.short c.long)
    (hp : Allowed c.short c.long W c.out)
    (hn : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) (β,E) D (err U R a (M/4)) v η
      (Forecast.sizes α c.short)) :
    EdgeDrift (c.spliceParam g q) (pureWeight c.m a R U c.short c.long c.out)
      (max (variation a β E A T) (Forecast.drift g.b.β D)) := by
  refine model_drift (c := c) hs.toSchedule hp ?_ hn.paths ?_
  · intro e i j hij
    change dist (c.spliceParam g q e.castSucc i) (c.spliceParam g q e.castSucc j) ≤ _
    exact (congrArg₂ dist (c.param_before g q e i) (c.param_before g q e j)).trans_le
      ((h.prior_estimates hs hp).2 e i j hij)
  · intro i
    unfold Clock.spliceParam
    rw [dite_eq_right (by simp)]
    rfl

end Kirchhoff.Unified.Stage.Bootstrap
