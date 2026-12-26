module

public import Unified.ForecastInitial
public import Unified.ForecastSignedRetiming
public import Weights.PhaseShotsBounds

@[expose] public section

/-!
# A selected integer, a completed shot and the next trial

A modal box on the previous support gives the dynamics after
retiming. The selected integer itself supplies both the previous
clock agreement and all upper bounds on the new extra waits.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.EdgeTypes Cascade.Factors
open Cascade.MarkTemplates Weights.Inverse Weights.CutReference
open Restore Metric Bootstrap
open Forecast (Parameter Orbit State)
open scoped BoundedContinuousFunction

variable {p M K : ℕ} [NeZero p] {a f g R β E L A T₀ B₀ d D μ : ℝ}
    {ν ρ C Λ κₜ H₀ κ H B' J W₀ J₀ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {hf : ∀ u, (P u).b.frame = CutFrame.frame u}
    {U S₀ H₁ : ℕ → ℝ} {u : ℕ → ℕ} {q : Passive.Constants}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {F G : Parameter → Orbit Label}
    {Q : Set Parameter} {t : State Label}


open Cascade.Directions (Op)
open Weights.Phase (schedule)
open Select (Selected)

variable {e : ℕ → ℕ} {n : ℕ} {r : HalfStay.Route}
    {Y : Label → ℕ → Op} {Z : ℕ → Label → ℕ → Op} {η x₀ L₀ C₀ : ℝ}

local notation "win" => Weights.Phase.width K
local notation "Data" => TrialData X b hf R μ A T₀ ν D C L Λ κₜ H₀ B₀ κ q K win U S₀ H₁
local notation "Funds" => TrialBudget a μ L ρ C D H₀ Λ H B' J ν
local notation "priorClk" => signedClock P p (M+1) S₀ H₁ (Weights.Phase.outgoing S₀ H₁ e)
local notation "nextExtra" => schedule S₀ H₁ e (M+1) n
local notation "nextOut" => Weights.Phase.outgoing S₀ H₁ nextExtra
local notation "nextClk" => signedClock P p (M+1+1) S₀ H₁ nextOut
local notation "drag" => fun i => Real.sqrt β * γ (ω i)
local notation "pred" => Forecast.Model a R (μ/4) β E W₀ J₀ (ν/2) U S₀ H₁ ω γ K win (M+1) Q F G t
local notation "start" => Select.candidateStart a R β ω γ K (M+1) F G t
local notation "ball" => closedBall (β,E) (ν/2)

theorem TrialData.selected_initial (hd : Data) (hb : Funds)
    (hs : Selected r S₀ H₁ e K (M+1) Y Z η x₀ n)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hE : L ≤ q.E-1)
    (hmodel : pred) (x : (priorClk).Shot a R β (μ/4) μ E d T₀ ω drag)
    (ht : t = Forecast.terminal priorClk β x.ε x.z)
    (hy : Bootstrap.bound priorClk a R (μ/4) β U x.ε x.z (signedTable (priorClk).m b X hf) D)
    (hw : Forecast.EdgeBox a R β A L₀ C₀ U S₀ H₁ ω γ M)
    (hv : max (Bootstrap.variation a β E A T₀) (Forecast.drift β W₀) ≤ Λ) :
    let c := nextClk
    let g := start
    let φ := fun e => signedValue b X hf (c.m.kind e)
    let z := (selected_clocks P p hs).1.shot x
    let X₀ := fun l s => c.before.state β z.ε z.z s l
    let loss := c.before.cost a R drag z.r
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g X₀ φ a R (μ/4) μ H₀ q.J E U K loss)
      (g.samples c X₀ E loss) (signedTable c.m b X hf) ball ∧
    EdgeDrift (Clock.forecast (c := c) β (g.samples c X₀ E loss))
      (pureWeight c.m a R U S₀ H₁ nextOut) Λ := by
  intro c g φ z X₀ loss
  have hret := (selected_clocks P p hs).1
  have hp := (selected_clocks P p hs).2
  have hz : Dynamics c.before a R (μ/4) β E A T₀ U ω drag z.ε z.z z.r :=
    Weights.Phase.History.dynamics (idx := ⟨ω⟩) (γ := γ) (e := nextExtra)
      (tag := tags (signs P)) (p := p) (M := M) z hw
  exact hd.shot_initial hb hp hL hD hH hE hmodel z
    (ht.trans (hret.shot_terminal x).symm) hz
    (hret.shot_nodeBound x (signedValue b X hf) hy) hv

theorem TrialData.selected_original (hd : Data) (hb : Funds)
    (hs : Selected r S₀ H₁ e K (M+1) Y Z η x₀ n)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀) (hE : L ≤ q.E-1)
    (hmodel : pred) (x : (priorClk).Shot a R β (μ/4) μ E d T₀ ω drag)
    (ht : t = Forecast.terminal priorClk β x.ε x.z)
    (hy : Bootstrap.bound priorClk a R (μ/4) β U x.ε x.z (signedTable (priorClk).m b X hf) D)
    (hw : Forecast.EdgeBox a R β A L₀ C₀ U S₀ H₁ ω γ M)
    (hv : max (Bootstrap.variation a β E A T₀) (Forecast.drift β W₀) ≤ Λ) :
    let c := nextClk
    let g := start
    let φ := fun e => signedValue b X hf (c.m.kind e)
    let X₀ := fun l s => (priorClk).state β x.ε x.z s l
    let loss := (priorClk).cost a R drag x.r
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g X₀ φ a R (μ/4) μ H₀ q.J E U K loss)
      (g.samples c X₀ E loss) (signedTable c.m b X hf) ball ∧
    EdgeDrift (Clock.forecast (c := c) β (g.samples c X₀ E loss))
      (pureWeight c.m a R U S₀ H₁ nextOut) Λ := by
  intro c g φ X₀ loss
  have hret := (selected_clocks P p hs).1
  let z := hret.shot x
  let X' := fun l s => c.before.state β z.ε z.z s l
  have hz : ∀ i s, s ≤ c.center (M+1) → X' i s = X₀ i s :=
    fun i _ hₛ => congrFun (hret.shot_state x (hₛ.trans_eq hret.N)) i
  have hl : ∀ s < c.center (M+1), c.before.cost a R drag z.r s = loss s :=
    fun _ hₛ => hret.shot_cost x (hₛ.trans_eq hret.N)
  rw [← g.box_congr c φ hz hl,← g.samples_congr c hz hl E]
  exact hd.selected_initial hb hs hL hD hH hE hmodel x ht hy hw hv

end Kirchhoff.Unified.Stage
