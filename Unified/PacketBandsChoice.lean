module

public import Unified.TrialPlan
public import Weights.PhaseInduction
public import Unified.SelectModel

@[expose] public section

/-!
# Selecting the signed count using the full packet forecast

Both the path tested during selection and the period read on the
new edge use the same parameter function on all candidate counts.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers)
open Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M k : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {v : ℕ → ℕ → Parameter}
    {U₀ : Label → ℕ → Directions.Op}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₀" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "route₀" => itinerary s.P b₁
local notation "fees" => u.levels.charges s.a R (μ/4) V₁ S₀ H₁ K u.Z
local notation "prop₀" => transfers s.X b₁ ω R M (middle S₀ H₁ e M) U₀
  v


variable {natural : ℕ → Parameter} {d V ε : ℝ}

theorem Plan.AtScale.packet_choice (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : ∀ j, e j ≤ width K)
    (hp : RoutePass route₀ S₀ H₁ e U₀ K M (reserve u.levels.η fees M))
    (hu : RegularPath route₀ S₀ H₁ e K M U₀ u.levels.C u.levels.q (allowance u.α₀ fees M))
    (hwin : Forecast.Window (minimum S₀ H₁ M) (width K) (minimum S₀ H₁ (M+1))
      (β₁,E₁) d V ε natural v) (hε : ε ≤ u.ξ) (hV : V ≤ u.ξ) :
    ∃ k : ℕ, Select.Selected route₀ S₀ H₁ e K M U₀ prop₀ u.levels.η
      (reserve u.levels.η fees M) k ∧
      Protected route₀ s.a R (μ/4) V₁ S₀ H₁ e K M k U₀ (prop₀ k) u.levels.η fees
        u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z ∧
      ∀ j ≤ k+1+minimum S₀ H₁ (M+1), ‖v k j - (β₁,E₁)‖ ≤ u.ξ := by
  have h := hw.phase.setup.ready
  obtain ⟨k,hs,hr⟩ := h.choose hω he hp hu hwin hε hV
    (Select.fill s.X ω R M (middle S₀ H₁ e M) v)
    (fun _ => Select.transfers_det (b := b₁) (X := s.X) hu.1)
    (fun _ _ _ => Select.fill_target (z := b₁))
  exact ⟨k,hs,protect_trials h.ready.clock h.setup.localBound h.correction
    h.setup.ends h.ready.loss h.half rfl h.ready.regular hs hr,
    fun j hj => (hwin.near k hs.mem j hj).trans hε⟩

end Damping.Clusters.Certified

