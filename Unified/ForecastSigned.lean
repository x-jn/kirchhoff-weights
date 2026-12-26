module

public import Unified.ForecastApply
public import Unified.TrialSystem

@[expose] public section

/-!
# Forecast boxes with the actual signed reference

The prediction uses half of the trial radius ν. The second half
is reserved for the variation inside the trial box. The moving pair may have been certified
on a different, larger set. The reference, loss sequence and sampled
states below are the ones entering the fixed point argument.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Damping.Waits (err)
open Stage Metric

theorem Model.trial_candidate {a R α β E D C η L : ℝ} {V S H : ℕ → ℝ}
    {K M W : ℕ} {ω : Label → ℝ} {γ : ℝ → ℝ} {P P' : Parameter → Orbit Label}
    {Q : Set Parameter} {t : State Label}
    (h : Model a R α β E D C η V S H ω γ K W M Q P P' t)
    (hω : ∀ i ∈ Restore.support M, 0 < ω i) (hη : η ≤ Bootstrap.allowance L 1) :
    Eligible (Select.candidateStart a R β ω γ K M P P' t) α β E D η L
      (err V R a (M/4)) (budget β D W a R V H) S H K W M ω (closedBall (β,E) η) :=
  ⟨rfl,rfl,hω,fun _ hx => mem_closedBall.mpr ((dist_eq_norm ..).le.trans hx),h.candidate.1,
    h.candidate.2.trans (mul_le_mul_of_nonneg_right hη (delta_pos ..).le)⟩

end Kirchhoff.Unified.Forecast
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

def signedValue (b : Values p) (X : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (k : EdgeTypes.K p Bool) (j : ℤ) (q : Parameter) : EdgeTypes.S k → Parameter :=
  signedReference X hf k (q,EdgeTypes.freq a f g b k) j

abbrev signedClock (P : CutAssembly.System a f g β E y T)
    (p M : ℕ) (S₀ H₁ : ℕ → ℝ) (u : ℕ → ℕ) : Clock Bool p M :=
  ⟨tags (signs P),S₀,H₁,u⟩

theorem signedValue_table (c : Clock Bool p (M+1)) (b : Values p) (X : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) :
    c.refValues (fun e => signedValue b X hf (c.m.kind e)) = signedTable c.m b X hf := rfl

local notation "Data" => TrialData X b hf R μ A T₀ ν D C L Λ κₜ H₀ B₀ κ q K W U S₀ H₁
local notation "Funds" => TrialBudget a μ L ρ C D H₀ Λ H B' J ν
local notation "clk" n => signedClock P p n S₀ H₁ u
local notation "drag" => fun i => Real.sqrt β * γ (ω i)
local notation "pred" n => Forecast.Model a R (μ/4) β E W₀ J₀ (ν/2) U S₀ H₁ ω γ K W n Q F G t
local notation "start" n => Select.candidateStart a R β ω γ K n F G t
local notation "ball" => closedBall (β,E) (ν/2)

theorem TrialData.half_reference (hd : Data) (hp : Allowed S₀ H₁ W u) (hν : 0 ≤ ν) (M : ℕ) :
    let c := clk (M+1)
    let ref := signedTable c.m b X hf
    Regular ref I (μ/4) L ball ∧ ExternalSize ref I μ L ball ∧ CommonMark ref I μ L ball := by
  intro c ref
  have hsub : ball ⊆ closedBall (β,E) ν :=
    fun _ hx => mem_closedBall.mpr ((mem_closedBall.mp hx).trans (half_le_self hν))
  obtain ⟨hr,he,hm,_⟩ := hd.stages u hp M
  exact ⟨fun e i j x hx y hy => hr e i j x (hsub hx) y (hsub hy),
    fun e i j hj x hx => he e i j hj x (hsub hx),
    fun e f hef x hx => hm e f hef x (hsub hx)⟩

theorem TrialData.empty_box (hd : Data) (hb : Funds)
    (hp : Allowed S₀ H₁ W u) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀)
    (hE : L ≤ q.E-1) (hmodel : pred 0) (ht : t = Forecast.empty E) :
    let c := clk (0+1)
    let g := start 0
    let φ := fun e => signedValue b X hf (c.m.kind e)
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g 0 φ a R (μ/4) μ H₀ q.J E U K 0)
      (g.samples c 0 E 0) (signedTable c.m b X hf) ball := by
  intro c g φ
  obtain ⟨hr,he,hm⟩ := hd.half_reference hp hb.inside.le 0
  have hω : ∀ i ∈ support 0, 0 < ω i :=
    fun _ hi => (Nat.not_lt_zero _ (mem_support.mp hi)).elim
  have h := hmodel.trial_candidate hω ((half_le_self hb.inside.le).trans (hb.allowance hL))
  exact h.empty_box c φ ht hd.scales.base hd.scales.uniform hp hd.scales.short
    hH hb.source hD hL hr hm (he.weaken hL hE hd.scales.base.gap.le)

theorem TrialData.shot_box (hd : Data) (hb : Funds)
    (hp : Allowed S₀ H₁ W u) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H₀)
    (hE : L ≤ q.E-1) (hmodel : pred M)
    (x : (clk M).Shot a R β (μ/4) μ E d T₀ ω drag)
    (ht : t = Forecast.terminal (clk M) β x.ε x.z)
    (hω : ∀ i ∈ support M, 0 < ω i)
    (hy : Bootstrap.bound (clk M) a R (μ/4) β U x.ε x.z (signedTable (clk M).m b X hf) D)
    (hpre : ∀ e i, (clk M).parameters β x.ε x.z e i ∈ ball) :
    let c := clk (M+1)
    let g := start M
    let φ := fun e => signedValue b X hf (c.m.kind e)
    let Z := fun l s => (clk M).state β x.ε x.z s l
    let loss := (clk M).cost a R drag x.r
    c.BoxModel a R (μ/4) β B' D U K (c.forecastBox g Z φ a R (μ/4) μ H₀ q.J E U K loss)
      (g.samples c Z E loss) (signedTable c.m b X hf) ball := by
  intro c g φ Z loss
  obtain ⟨hr,he,hm⟩ := hd.half_reference hp hb.inside.le M
  have h := hmodel.trial_candidate hω ((half_le_self hb.inside.le).trans (hb.allowance hL))
  exact h.shot_box c φ x ht hy hpre hd.scales.base hd.scales.uniform hp hd.scales.short
    hH hb.source hD hL hr hm (he.weaken hL hE hd.scales.base.gap.le)

end Kirchhoff.Unified.Stage
