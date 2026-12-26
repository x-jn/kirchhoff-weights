module

public import Unified.PacketForecastSolved
public import Unified.PacketForecastStepPlan

@[expose] public section

/-! # Physical histories supply all parameter windows for finite induction -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)

namespace PacketScale

variable {d : PacketScale s U w}
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₀ H₁ K u.Z


variable {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op}
    {Q : ∀ M, (ℕ → ℕ) → PacketShot d c p M → Prop}
    {t : Forecast.Packet.State d.points d.radius}


theorem AtPlan.forecast_shots (h : d.AtPlan u B C) (ha : u.ForecastAt d.R)
    (hstrong : ∀ M e (x : PacketShot d c p M), Q M e x → x.Follows u)
    (hzero : d.Model u 0 ⟨0,E₁⟩ →
      d.AtProposal u B C Q 0 0 (fun _ _ => 1) ⟨0,E₁⟩)
    (hsucc : ∀ M (e : ℕ → ℕ) (x : PacketShot d c p (M+1)), x.Solved u B C e →
      Q (M+1) e x → (∀ j, e j ≤ width K) →
      RoutePass route₀ S₀ H₁ e x.transfer K (M+1) (reserve u.levels.η fees (M+1)) →
      RegularPath route₀ S₀ H₁ e K (M+1) x.transfer u.levels.C u.levels.q
        (allowance u.α₀ fees (M+1)) →
      d.Model u (M+1) (x.terminal K) →
      d.AtProposal u B C Q (M+1) e x.transfer (x.terminal K)) :
    ∀ M : ℕ, 0 < M → ∃ (e : ℕ → ℕ) (x : PacketShot d c p M),
      (∀ j, e j ≤ width K) ∧ x.Valid u B C e ∧ x.cl.Prepared μ x.path := by
  have hm₀ := h.forecast_zero ha
  refine h.shots Q (Model.step hm₀ (hzero hm₀)) ?_
  rintro (_|M) e x hx hq he hp hr
  · have hn : 0 < x.cl.center 0 := x.start
    rw [x.cl.center_zero] at hn
    exact (Nat.lt_irrefl _ hn).elim
  · have hm := hx.forecast h ha he (hstrong _ _ _ hq)
    exact Model.step hm (hsucc M e x hx hq he hp hr hm)

end PacketScale
end Damping.Clusters.Certified
