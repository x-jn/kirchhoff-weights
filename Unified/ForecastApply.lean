module

public import Unified.ForecastEligible
public import Unified.ForecastReserve

@[expose] public section

/-!
# Applying the two budgets at the same radius

The trial budget controls the jump between the last reading of the
old shot and the first reading of the forecast. The setup controls
membership in the reference ball. Both estimates apply to every
forecast obtained from the physical input.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Stage
open Damping.Waits (err)
open Metric

variable {a R α β μ E D J L B C A Z T H₀ F C₀ Y ν ρ κ W : ℝ}
    {V S H loss : ℕ → ℝ} {Q : Set Parameter} {q : Passive.Constants}
    {γ : ℝ → ℝ} {ω : Label → ℝ} {P P' : Parameter → Orbit Label}
    {t : State Label} {e : ℕ → ℕ} {K N M : ℕ}

theorem Model.for_trial
    (h : Model a R α β E W J ν V S H ω γ K N M (closedBall (β,E) ρ) P P' t)
    (hi : Input q a R α β E Y V S H ω γ e K N M loss t)
    (hb : EdgeBox a R β A F C₀ V S H ω γ M)
    (hr : TrialBudget a μ L ρ C D T Z H₀ B κ ν) (hL : 0 ≤ L) :
    Eligible (Select.candidateStart a R β ω γ K M P P' t) α β E W ν L
      (err V R a (M/4)) (budget β W N a R V H) S H K N M ω (closedBall (β,E) ρ) := by
  refine h.eligible ?_ ?_ hi.small (Or.inl (hr.allowance hL))
  · intro i hᵢ
    exact hb.pos _ (Restore.mem_support.mpr
      ((Restore.mem_support.mp hᵢ).trans (Nat.lt_succ_self M)))
  · intro x hx
    exact mem_closedBall.mpr ((dist_eq_norm ..).le.trans (hx.trans (hr.radius hL)))

end Kirchhoff.Unified.Forecast

namespace Kirchhoff.Unified.Select

open Cascade Cascade.MarkTemplates Cascade.Factors Weights.CutReference
open Weights.Coupled Weights.Phase Set Metric Modal.Mark
open Forecast (Parameter Orbit State)

variable {a f g β E R ρ τ θ μ δ ν α D Z B F C W J L Y κ : ℝ} {V : Set Key}
    {B₀ : Fin 4 → Return} {y : Key → Pair}
    {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B₀ V y T} {X : Four m P} {p K M : ℕ} [NeZero p] {z : Param p}
    {b : Levels} {q : Stage.Passive.Constants}
    {𝒱 S H loss : ℕ → ℝ} {e : ℕ → ℕ} {w : Label → ℝ} {γ : ℝ → ℝ}
    {A A' : Parameter → Orbit Label} {t : State Label}

theorem Setup.eligible {ρ' C' D' T' Z' H' B' J' : ℝ}
    (h : Setup X K z b θ μ δ ν α D Z R 𝒱 S H B F W J L Y q (closedBall (β,E) ρ) ρ τ)
    (hin : Forecast.Input q a R α β E Y 𝒱 S H w γ e K (width K) M loss t)
    (hb : Forecast.EdgeBox a R β B F C 𝒱 S H w γ M)
    (hl : Forecast.Marked A (closedBall (β,E) ρ) M J L)
    (hr : Forecast.Marked A' (closedBall (β,E) ρ) (M+1) J L)
    (hu : Stage.TrialBudget a μ κ ρ' C' D' T' Z' H' B' J' ν) (hk : 0 ≤ κ) :
    Forecast.Eligible (candidateStart a R β w γ K M A A' t) α β E W ν κ
      (Damping.Waits.err 𝒱 R a (M/4)) (Forecast.budget β W (width K) a R 𝒱 H) S H
      K (width K) M w (closedBall (β,E) ρ) := by
  refine (h.forecast hin hb hl hr).eligible ?_ ?_ hin.small (Or.inl (hu.allowance hk))
  · intro i hi
    exact hb.pos _ (Stage.Restore.mem_support.mpr
      ((Stage.Restore.mem_support.mp hi).trans (Nat.lt_succ_self M)))
  · intro x hx
    exact mem_closedBall.mpr ((dist_eq_norm ..).le.trans (hx.trans h.near))

end Kirchhoff.Unified.Select
