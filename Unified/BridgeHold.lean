module

public import Unified.BridgePrior
public import Unified.PacketBandsSplice

@[expose] public section

/-! # Holding the old loops and comparing their costs in the same box -/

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
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "fees" => u.levels.charges s.a d.R (μ/4) V₁ S₁ H₁ K u.Z


variable {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op} {g : PastData d K M}

variable {cl : Clock Bool p (M+1)} {out f : ℕ → ℕ}
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame
local notation "cl₀" => signedClock s.P p (M+1) S₁ H₁ out
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (g.Y cl z) (g.Z cl) (g.E cl)

variable {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long} {τ : ℕ → ℝ}
local notation "sys₀" => d.system c cl hN (fun _ => 1) hs
local notation "weight₀" => cl.trialWeight s.a d.R (μ/4) V₁ K

set_option warningAsError true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Prior.hold (h : d.Prior u B C e T g)
    (hw : d.AtPlan u B C) (hp : u.Past C d.R) (hc : cl = cl₀)
    (ho : Weights.Phase.outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hf : ∀ j, f j ≤ width K)
    {κ : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (ha : d.Opened u B C cl box₀ hN hs τ κ) :
    d.Held u cl hN hs (fun t : (box₀).box => t.val) κ e T ∧
    ∀ t : (box₀).box, ∀ i < cl.center M,
      |g.loss i - (sys₀).cost t.val (κ t) i| ≤
        Stage.radius s.a d.R V₁ cl.short cl.long cl.out i * (u.oldRate * weight₀ i) := by
  cases h with
  | zero =>
    refine ⟨d.held_zero u cl hN hs _ κ,?_⟩
    intro t i hi
    rw [cl.center_zero] at hi
    exact (Nat.not_lt_zero i hi).elim
  | step hx _ _ _ _ =>
    exact (hx.toValid.splice hw hp hc ho he hf ha).2

end PacketScale
end Damping.Clusters.Certified
