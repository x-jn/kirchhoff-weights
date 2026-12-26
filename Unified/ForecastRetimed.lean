module

public import Unified.ForecastEligible
public import Unified.ForecastCongr
public import Unified.RetimingBound

@[expose] public section

/-!
# Reuse of the previous shot after changing the next wait

The auxiliary shot on the restricted new clock is eliminated.
Both the forecast box and the parameter samples in the conclusion
refer to the original old state and the original old costs.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.EdgeTypes (S I)
open Cascade.Directions (Pair)
open Stage Stage.Bootstrap Weights.Inverse

variable {σ : Type} {p M K W : ℕ} [NeZero p]
    {a R α β μ d T A E D J L B r v η : ℝ} {ω δ : Label → ℝ}
    {q : Passive.Constants} {V : ℕ → ℝ} {Q : Set Parameter} {g : Start}

theorem Eligible.retimed_box {old : Restore.Clock σ p M}
    (c : Restore.Clock σ p (M+1))
    (h : Eligible g α β E J η L r v c.short c.long K W M ω Q)
    (hret : Restore.Clock.Retiming old c.before)
    (φ : ∀ k : Cascade.EdgeTypes.K p σ, ℤ → Pair → S k → Pair)
    (y : old.Shot a R β α μ E d T ω δ)
    (ht : g.t = terminal old β y.ε y.z)
    (hy : NodeBound old.m I α (pureWeight old.m a R V old.short old.long old.out)
      (y.z.1 - evaluate (fun e i => φ (old.m.kind e) i.val) (old.parameters β y.ε y.z)) D)
    (hpre : ∀ e i, old.parameters β y.ε y.z e i ∈ Q)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues fun e => φ (c.m.kind e)) I α L Q)
    (hm : CommonMark (c.refValues fun e => φ (c.m.kind e)) I μ L Q)
    (he : ExternalSize (c.refValues fun e => φ (c.m.kind e)) I α (q.E-1) Q) :
    let X := fun l s => old.state β y.ε y.z s l
    let loss := old.cost a R δ y.r
    let F := fun e => φ (c.m.kind e)
    c.BoxModel a R α β B D V K (c.forecastBox g X F a R α μ A q.J E V K loss)
      (g.samples c X E loss) (c.refValues F) Q := by
  intro X loss F
  have hx : ∀ i s, s ≤ c.center M →
      Start.history c β (hret.shot y).ε (hret.shot y).z i s = X i s := by
    intro i s hₛ
    exact congrFun (hret.shot_state y (hₛ.trans_eq hret.N)) i
  have hl : ∀ s < c.center M, c.before.cost a R δ (hret.shot y).r s = loss s :=
    fun _ hₛ => hret.shot_cost y (hₛ.trans_eq hret.N)
  rw [← g.box_congr c F hx hl,← g.samples_congr c hx hl E]
  exact h.shot_box c F (hret.shot y) (ht.trans (hret.shot_terminal y).symm)
    (hret.shot_nodeBound y φ hy) (hret.shot_parameters_mem y hpre)
    hs u hp hS hA hB hD hL hr hm he

end Kirchhoff.Unified.Forecast
