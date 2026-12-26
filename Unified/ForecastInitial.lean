module

public import Unified.ForecastSigned
public import Unified.BootstrapSpliced

@[expose] public section

/-!
# Parameter drift and the signed trial from the same forecast

The old parameters, the active fit and the drift estimate refer to
one and the same signed table. The permitted half-radius leaves room
for the subsequent trial.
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

theorem TrialData.empty_initial (hd : Data) (hb : Funds)
    (hp : Allowed S₀ H₁ W u) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀)
    (hE : L ≤ q.E-1) (hmodel : pred 0) (ht : t = Forecast.empty E)
    (hv : max (Bootstrap.variation a β E A T₀) (Forecast.drift β W₀) ≤ Λ) :
    let c := clk (0+1)
    let g := start 0
    let φ := fun e => signedValue b X hf (c.m.kind e)
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g 0 φ a R (μ/4) μ H₀ q.J E U K 0)
      (g.samples c 0 E 0) (signedTable c.m b X hf) ball ∧
    EdgeDrift (Clock.forecast (c := c) β (g.samples c 0 E 0))
      (pureWeight c.m a R U S₀ H₁ u) Λ := by
  intro c g φ
  refine ⟨hd.empty_box hb hp hL hD hH hE hmodel ht,?_⟩
  let Y : Parameters c.before.m Parameter := fun e => Fin.elim0 e
  have ho := Bootstrap.Previous.zero c a R (μ/4) β E A T₀ U Y
  have hj := g.empty_splice c (K := K) (β := β) rfl rfl E Y
  exact (hd.scales.spliced (c := c) (g := g) ho hp hmodel.candidate.1 le_rfl hv hj).2

theorem TrialData.shot_initial (hd : Data) (hb : Funds)
    (hp : Allowed S₀ H₁ W u) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀)
    (hE : L ≤ q.E-1) (hmodel : pred M)
    (x : (clk M).Shot a R β (μ/4) μ E d T₀ ω drag)
    (ht : t = Forecast.terminal (clk M) β x.ε x.z)
    (hx : Dynamics (clk M) a R (μ/4) β E A T₀ U ω drag x.ε x.z x.r)
    (hy : Bootstrap.bound (clk M) a R (μ/4) β U x.ε x.z (signedTable (clk M).m b X hf) D)
    (hv : max (Bootstrap.variation a β E A T₀) (Forecast.drift β W₀) ≤ Λ) :
    let c := clk (M+1)
    let g := start M
    let φ := fun e => signedValue b X hf (c.m.kind e)
    let Z := fun l s => (clk M).state β x.ε x.z s l
    let loss := (clk M).cost a R drag x.r
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g Z φ a R (μ/4) μ H₀ q.J E U K loss)
      (g.samples c Z E loss) (signedTable c.m b X hf) ball ∧
    EdgeDrift (Clock.forecast (c := c) β (g.samples c Z E loss))
      (pureWeight c.m a R U S₀ H₁ u) Λ := by
  intro c g φ Z loss
  have hpre := (hx.estimates hd.scales.prior hp).2.1
  refine ⟨hd.shot_box hb hp hL hD hH hE hmodel x ht hx.positive hy hpre,?_⟩
  have ho : Bootstrap.Previous c a R (μ/4) β E A T₀ U (c.before.parameters β x.ε x.z) :=
    Or.inr ⟨ω,drag,x.ε,x.z,x.r,hx,rfl⟩
  have hr := Forecast.roots x hd.scales.base.toSchedule hx.positive
  have hj := g.forecast_splice c (K := K) (β := β) (ε := x.ε) (z := x.z)
    (loss := loss) (E := E) rfl rfl (Forecast.energy_history x)
    (fun e i => (hr _ (c.before.stamp_le e i)).1)
    (fun e i => (hr _ (c.before.stamp_le e i)).2)
  exact (hd.scales.spliced (c := c) (g := g) ho hp hmodel.candidate.1 le_rfl hv hj).2

end Kirchhoff.Unified.Stage
