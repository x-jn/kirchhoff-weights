module

public import Unified.ForecastAllowance
public import Unified.ForecastBase
public import Unified.SelectKnown

@[expose] public section

/-!
# The selected physical pair supplies the input to the trial box

The incoming state is the one used to select a common waiting time.
Both cases use the same parameter ball and the same retained labels.
No further assumption on the size of that ball relative to the
Lipschitz constant of the active reference is needed.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.EdgeTypes (I)
open Cascade.Directions (Pair)
open Stage Stage.Bootstrap Weights.Inverse
open Damping.Waits (incoming err)

variable {σ : Type} {p M K W : ℕ} [NeZero p]
    {a R α β μ d T A E D J L B r v η C : ℝ} {ω δ : Label → ℝ}
    {q : Passive.Constants} {V S H : ℕ → ℝ} {Q : Set Parameter}
    {γ : ℝ → ℝ} {P P' : Parameter → Orbit Label} {t : State Label} {g : Start}

/-- Inputs depending on the forecast, with no old or new clock. -/
structure Eligible (g : Start) (α β E J η L r v : ℝ) (S H : ℕ → ℝ)
    (K W M : ℕ) (ω : Label → ℝ) (Q : Set Parameter) : Prop where
  labels : g.b.old = oldLabels K M
  beta : g.b.β = β
  positive : ∀ i ∈ Restore.support M, 0 < ω i
  region : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q
  prediction : Prediction g.b g.P g.Q g.z (incoming S H M) W (incoming S H (M+1)) (β,E)
    J r v η (sizes α S)
  jump : ‖view g.b g.z - parameter (incomingPassive M) β g.t‖ ≤ allowance L 1 * delta α S K M

theorem Model.eligible
    (h : Model a R α β E J C η V S H ω γ K W M Q P P' t)
    (hω : ∀ i ∈ Restore.support M, 0 < ω i)
    (hQ : ∀ x, ‖x - (β,E)‖ ≤ η → x ∈ Q)
    (ht : ∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α S i)
    (hj : η ≤ allowance L 1 ∨ Jumps α β L S) :
    Eligible (Select.candidateStart a R β ω γ K M P P' t) α β E J η L
      (err V R a (M/4)) (budget β J W a R V H) S H K W M ω Q := by
  refine ⟨rfl,rfl,hω,hQ,h.candidate.1,?_⟩
  rcases hj with h₁|h₁
  · exact h.candidate.2.trans (mul_le_mul_of_nonneg_right h₁ (delta_pos ..).le)
  · exact h₁ K M t ht

theorem Eligible.shot_box (c : Restore.Clock σ p (M+1))
    (h : Eligible g α β E J η L r v c.short c.long K W M ω Q)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    (y : c.before.Shot a R β α μ E d T ω δ)
    (ht : g.t = terminal c.before β y.ε y.z)
    (hy : NodeBound c.before.m I α (pureWeight c.before.m a R V c.short c.long c.out)
      (y.z.1 - evaluate (c.prefixTable φ) (c.before.parameters β y.ε y.z)) D)
    (hpre : ∀ e i, c.before.parameters β y.ε y.z e i ∈ Q)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q) :
    let X := Start.history c β y.ε y.z
    let loss := c.before.cost a R δ y.r
    c.BoxModel a R α β B D V K (c.forecastBox g X φ a R α μ A q.J E V K loss)
      (g.samples c X E loss) (c.refValues φ) Q :=
  g.shot_box_of_change c φ y h.labels h.beta ht h.positive hy hpre hs u hp h.prediction
    h.jump h.region hS hA hB hD hL hr hm he

theorem Eligible.empty_box (c : Restore.Clock σ p (0+1))
    (h : Eligible g α β E J η L r v c.short c.long K W 0 ω Q)
    (φ : ∀ e : Fin (0+1), ℤ → Parameter → c.Axis e → Pair)
    (ht : g.t = empty E)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q) :
    c.BoxModel a R α β B D V K (c.forecastBox g 0 φ a R α μ A q.J E V K 0)
      (g.samples c 0 E 0) (c.refValues φ) Q :=
  g.empty_box c φ h.labels h.beta ht hs u hp h.prediction h.region hS hA hB hD hL hr hm he

end Kirchhoff.Unified.Forecast

namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Weights.Phase Metric Set Filter Modal.Mark
open Forecast (Parameter Orbit State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F W J L Y : ℝ} {V : Set Key} {B₀ : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M : ℕ} [NeZero p] {z : Param p}
    {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H loss : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {U : Label → ℕ → Op} {t : State Label}

theorem Known.eligible
    (h : Known X K z b θ μ δ ν α D Z R 𝒱 S H B F W J Y q ρ τ γ)
    (hw : ∀ i, |w i - R * Ω a f g (factors z) i| ≤ D)
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ (Weights.Phase.outgoing S H e)
      K (width K) M loss t)
    (hj : ν ≤ Stage.Bootstrap.allowance L 1 ∨ Forecast.Jumps α β L S) :
    let A := Forecast.Native.physical m a f g w R
    Forecast.Eligible (candidateStart a R β w γ K M (A M) (A (M+1)) t) α β E W ν L
      (Damping.Waits.err 𝒱 R a (M/4)) (Forecast.budget β W (width K) a R 𝒱 H) S H
      K (width K) M w (closedBall (β,E) ρ) := by
  refine (h.model hw hin).eligible ?_ ?_ hin.small hj
  · intro i hi
    exact (h.boxes w hw M).pos _ (Stage.Restore.mem_support.mpr
      ((Stage.Restore.mem_support.mp hi).trans (Nat.lt_succ_self M)))
  · intro x hx
    exact mem_closedBall.mpr ((dist_eq_norm ..).le.trans (hx.trans h.setup.near))

end Kirchhoff.Unified.Select
