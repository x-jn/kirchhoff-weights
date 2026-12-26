module

public import Unified.ForecastSigned
public import Unified.ForecastRetimed

@[expose] public section

/-!
# Original and retimed coordinates of a signed extension

Both descriptions give the same trial box. The original one is
convenient for the induction over histories. The retimed one uses
the very clock occurring in the proof of the fixed point estimates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors
open Cascade.MarkTemplates Weights.Inverse Weights.CutReference
open Restore Metric Bootstrap
open Forecast (Parameter Orbit State)
open scoped BoundedContinuousFunction

variable {p M K W : ℕ} [NeZero p] {a f g R β E L A T₀ B₀ d D μ : ℝ}
    {ν ρ C Λ κₜ H₀ κ H B' J W₀ J₀ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {hf : ∀ u, (P u).b.frame = CutFrame.frame u}
    {U S₀ H₁ : ℕ → ℝ} {u : ℕ → ℕ} {q : Passive.Constants}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {F G : Parameter → Orbit Label}
    {Q : Set Parameter} {t : State Label}

local notation "Data" => TrialData X b hf R μ A T₀ ν D C L Λ κₜ H₀ B₀ κ q K W U S₀ H₁
local notation "Funds" => TrialBudget a μ L ρ C D H₀ Λ H B' J ν
local notation "clk" n => signedClock P p n S₀ H₁ u
local notation "drag" => fun i => Real.sqrt β * γ (ω i)
local notation "pred" n => Forecast.Model a R (μ/4) β E W₀ J₀ (ν/2) U S₀ H₁ ω γ K W n Q F G t
local notation "start" n => Select.candidateStart a R β ω γ K n F G t
local notation "ball" => closedBall (β,E) (ν/2)

theorem TrialData.retimed_shot {old : Clock Bool p M} (hd : Data) (hb : Funds)
    (hp : Allowed S₀ H₁ W u) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀)
    (hE : L ≤ q.E-1) (hmodel : pred M)
    (hret : Clock.Retiming old (clk M))
    (x : old.Shot a R β (μ/4) μ E d T₀ ω drag)
    (ht : t = Forecast.terminal old β x.ε x.z)
    (hω : ∀ i ∈ support M, 0 < ω i)
    (hy : Bootstrap.bound old a R (μ/4) β U x.ε x.z (signedTable old.m b X hf) D)
    (hpre : ∀ e i, old.parameters β x.ε x.z e i ∈ ball) :
    let c := clk (M+1)
    let g := start M
    let φ := fun e => signedValue b X hf (c.m.kind e)
    let Z := fun l s => (clk M).state β (hret.shot x).ε (hret.shot x).z s l
    let loss := (clk M).cost a R drag (hret.shot x).r
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g Z φ a R (μ/4) μ H₀ q.J E U K loss)
      (g.samples c Z E loss) (signedTable c.m b X hf) ball := by
  exact hd.shot_box hb hp hL hD hH hE hmodel (hret.shot x)
    (ht.trans (hret.shot_terminal x).symm) hω
    (hret.shot_nodeBound x (signedValue b X hf) hy)
    (hret.shot_parameters_mem x hpre)

theorem TrialData.retimed_box {old : Clock Bool p M} (hd : Data) (hb : Funds)
    (hp : Allowed S₀ H₁ W u) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀)
    (hE : L ≤ q.E-1) (hmodel : pred M)
    (hret : Clock.Retiming old (clk M))
    (x : old.Shot a R β (μ/4) μ E d T₀ ω drag)
    (ht : t = Forecast.terminal old β x.ε x.z)
    (hω : ∀ i ∈ support M, 0 < ω i)
    (hy : Bootstrap.bound old a R (μ/4) β U x.ε x.z (signedTable old.m b X hf) D)
    (hpre : ∀ e i, old.parameters β x.ε x.z e i ∈ ball) :
    let c := clk (M+1)
    let g := start M
    let φ := fun e => signedValue b X hf (c.m.kind e)
    let Z := fun l s => old.state β x.ε x.z s l
    let loss := old.cost a R drag x.r
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g Z φ a R (μ/4) μ H₀ q.J E U K loss)
      (g.samples c Z E loss) (signedTable c.m b X hf) ball := by
  intro c g φ Z loss
  obtain ⟨hr,he,hm⟩ := hd.half_reference hp hb.inside.le M
  have h := hmodel.trial_candidate hω ((half_le_self hb.inside.le).trans (hb.allowance hL))
  exact h.retimed_box c hret (signedValue b X hf) x ht hy hpre
    hd.scales.base hd.scales.uniform hp hd.scales.short
    hH hb.source hD hL hr hm (he.weaken hL hE hd.scales.base.gap.le)

section Select

open Weights.Phase (schedule common_allowed)
open Select (Selected)
open Cascade.Directions (Op)

theorem selected_clocks {n : ℕ} {e : ℕ → ℕ} {r : HalfStay.Route}
    {U : Label → ℕ → Op} {Z : ℕ → Label → ℕ → Op} {η x : ℝ}
    (P : CutAssembly.System a f g β E y T) (p : ℕ)
    (h : Selected r S₀ H₁ e K M U Z η x n) :
    let u := Weights.Phase.outgoing S₀ H₁ (schedule S₀ H₁ e M n)
    Clock.Retiming (signedClock P p M S₀ H₁ (Weights.Phase.outgoing S₀ H₁ e))
      (signedClock P p M S₀ H₁ u) ∧ Allowed S₀ H₁ (Weights.Phase.width K) u := by
  intro u
  refine ⟨⟨rfl,rfl,rfl,?_⟩,common_allowed S₀ H₁ h.bounded⟩
  intro j hj
  exact congrArg (Weights.Phase.minimum S₀ H₁ j + ·) (h.before j hj).symm

end Select

end Kirchhoff.Unified.Stage
