module

public import Unified.PacketSamplePrevious
public import Unified.BridgePrior

@[expose] public section

/-!
# Uniform parameter displacement over every finite trial

Only the entering edge uses the new prediction. All preceding
edges, including the last incoming reading at the old middle,
use the solved history.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors anchor)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

open Kirchhoff.Weights.Cluster (stageWeight spectralParam)
open Kirchhoff.Weights.Phase (outgoing)
open MeasureTheory

namespace PacketScale

variable {B C : ℝ} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e f out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "sys" => d.system c cl hN (fun _ => 1) hs

variable {g : PastData d K M} {T : Label → ℕ → Directions.Op}

local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (g.Y cl z) (g.Z cl) (g.E cl)
local notation "last₀" => Fin.last M

set_option maxRecDepth 4096 in
set_option maxHeartbeats 460000 in
theorem Prior.hshift
    (h : d.Prior u B C e T g) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hc : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (ho : outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hb : ∀ j, f j ≤ width K)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (hnew : ∀ t : (box₀).box, ∀ i : cl.Time last₀,
      dist (g.model cl last₀ i) ((sys).sourceParams t.val (stop t) last₀ i) ≤
        cl.trialWeight s.a d.R (μ/4) V₁ K (cl.stamp last₀ i) *
          (Stage.energyCap s.a u.κ.leading μ+1)) :
    ∀ t : (box₀).box, ∀ j (i : cl.Time j),
      dist (g.model cl j i) ((sys).sourceParams t.val (stop t) j i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp j i) *
          (Stage.energyCap s.a u.κ.leading μ+1) := by
  intro t j
  induction j using Fin.lastCases with
  | last =>
    intro i
    rw [← show cl.short = S₁ from congrArg Clock.short hc,
      ← show cl.long = H₁ from congrArg Clock.long hc,
      ← show cl.out = out from congrArg Clock.out hc]
    exact hnew t i
  | cast j =>
    cases h with
    | zero => exact Fin.elim0 j
    | step hx hf _ _ _ =>
      exact hw.previous_shift (stop := stop) hp hx hf hc ho he hb hop t j.castSucc j.isLt

end PacketScale
end Damping.Clusters.Certified
