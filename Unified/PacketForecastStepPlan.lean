module

public import Unified.PacketForecastReady
public import Unified.PacketBandsFinite

@[expose] public section

/-! # Feeding the common packet prediction into the signed count induction -/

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

abbrev proposal (d : PacketScale s U w) (K M : ℕ)
    (t : Forecast.Packet.State d.points d.radius) :=
  Forecast.Packet.params (d.forecast K M)
    (Forecast.inClock s.a M M (d.forecastOrbit M))
    (Forecast.inClock s.a M (M+1) (d.forecastOrbit (M+1))) t

abbrev natural (d : PacketScale s U w) (K M : ℕ)
    (t : Forecast.Packet.State d.points d.radius) :=
  Forecast.Packet.natural (d.forecast K M)
    (Forecast.inClock s.a M M (d.forecastOrbit M)) t

local notation "candidate₀" => d.proposal K M t

def AtProposal (d : PacketScale s U w) (u : Plan b μ K z) (B C : ℝ)
    (Q : ∀ M, (ℕ → ℕ) → PacketShot d c p M → Prop)
    (M : ℕ) (e : ℕ → ℕ) (T : Label → ℕ → Directions.Op)
    (t : Forecast.Packet.State d.points d.radius) : Prop :=
  let S := s.trialS d.R
  let H := s.trialH d.R
  let W := s.trialU d.R
  let D := u.levels.charges s.a d.R (μ/4) W S H K u.Z
  let v := d.proposal K M t
  let P := transfers s.X (factors z) d.ω d.R M (middle S H e M) T v
  ∀ n, Select.Selected route₀ S H e K M T P u.levels.η (reserve u.levels.η D M) n →
    Protected route₀ s.a d.R (μ/4) W S H e K M n T (P n) u.levels.η D
      u.levels.C u.levels.q u.α₀ u.levels.A u.levels.G u.levels.c u.θ μ u.Z →
    (∀ j ≤ n+1+minimum S H (M+1), ‖v n j - (β₁,E₁)‖ ≤ u.ξ) →
    let f := Weights.Phase.schedule S H e M n
    ∃ y : PacketShot d c p (M+1), y.Solved u B C f ∧ Q (M+1) f y ∧
      StepClose s.a d.R (μ/4) W S H f K M (P n) y.transfer u.Z


theorem Model.step (hm : d.Model u M t) (h : d.AtProposal u B C Q M e T t) :
    d.Step u B C Q M e T :=
  ⟨d.natural K M t,candidate₀,_,_,_,hm.paths,le_rfl,hm.variation,h⟩

end PacketScale
end Damping.Clusters.Certified
