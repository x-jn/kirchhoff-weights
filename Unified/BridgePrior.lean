module

public import Unified.PacketForecastBranches
public import Damping.SpectralPacketShots
public import Damping.SpectralPacketEnergy

@[expose] public section

/-! # The two sources of a finite packet history -/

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
inductive Prior (d : PacketScale s U w) (u : Plan b μ K z) (B C : ℝ) :
    ∀ {M : ℕ}, (ℕ → ℕ) → (Label → ℕ → Directions.Op) → PastData d K M → Prop
  | zero : Prior d u B C 0 (fun _ _ => 1) (PastData.empty d K)
  | step {M : ℕ} {e : ℕ → ℕ} {x : PacketShot d c p (M+1)}
      (hx : x.Solved u B C e) (hf : x.Follows u) (he : ∀ j, e j ≤ width K)
      (hp : RoutePass (itinerary s.P (factors z)) (s.trialS d.R) (s.trialH d.R) e x.transfer K (M+1) (reserve u.levels.η (u.levels.charges s.a d.R (μ/4) (s.trialU d.R) (s.trialS d.R) (s.trialH d.R) K u.Z) (M+1)))
      (hr : RegularPath (itinerary s.P (factors z)) (s.trialS d.R) (s.trialH d.R) e K (M+1) x.transfer u.levels.C u.levels.q
        (allowance u.α₀ (u.levels.charges s.a d.R (μ/4) (s.trialU d.R) (s.trialS d.R) (s.trialH d.R) K u.Z) (M+1))) :
      Prior d u B C e x.transfer (x.pastData K)

variable {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op} {g : PastData d K M}

theorem Prior.bounded (h : d.Prior u B C e T g) : ∀ j, e j ≤ width K := by
  cases h with
  | zero => exact fun _ => Nat.zero_le _
  | step _ _ he _ _ => exact he

theorem AtPlan.of_prior (hw : d.AtPlan u B C) (ha : u.ForecastAt d.R)
    (h : ∀ {M : ℕ} {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op} {g : PastData d K M},
      d.Prior u B C e T g → d.Model u M g.state →
        d.AtProposal u B C (fun _ _ x => x.Follows u) M e T g.state) :
    ∀ M : ℕ, 0 < M → ∃ (e : ℕ → ℕ) (x : PacketShot d c p M),
      (∀ j, e j ≤ width K) ∧ x.Valid u B C e ∧ x.cl.Prepared μ x.path := by
  apply hw.forecast_shots (Q := fun _ _ x => x.Follows u) ha (fun _ _ _ h => h)
  · exact h .zero
  · intro M e x hx hf he hp hr
    exact h (.step hx hf he hp hr)

end PacketScale
end Damping.Clusters.Certified
