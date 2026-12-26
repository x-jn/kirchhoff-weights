module

public import Unified.PacketBandsHeld
public import Unified.BridgeScale
public import Damping.SpectralPacketAnchors

@[expose] public section

/-!
# The solved packet supplies the full history of the spliced box

The active and side coordinates, the energy account and the trajectory
of the old packet are those of one solved point. The transfer table and
the loss comparison can be used for every point of the new box.
-/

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
open Kirchhoff.Unified.Select (transfers connectionPeriod)
open Kirchhoff.Weights.Old (Period)
open Kirchhoff.Weights.Cluster (spectralParam)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (OldHistory)


namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M}
    {e f out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)} {hN : 0 < cl.N}
    {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "a₀" => d.system c cl hN (fun _ => 1) hs
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "g₀" => x.pastData K
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (PacketScale.PastData.Y (g₀) cl z) (PacketScale.PastData.Z (g₀) cl) (PacketScale.PastData.E (g₀) cl)
local notation "weight₀" => cl.trialWeight s.a d.R (μ/4) V₁ K

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem Valid.splice (h : x.Valid u B C e) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hc : cl = signedClock s.P p (M+1) S₀ H₁ out)
    (ho : Weights.Phase.outgoing S₀ H₁ f = out)
    (he : ∀ j < M, f j = e j) (hf : ∀ j, f j ≤ width K)
    {κ : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (ha : d.Opened u B C cl box₀ hN hs τ κ) :
    (∀ t : (box₀).box, OldHistory (b := s.a) (R := d.R)
      (D := fun i => spectralParam β₁ γ (d.ω i))
      (ν := d.F.windows.law (d.F.curve PacketScale.beta_one d.inside)) x.g a₀
      (μ/4) V₁ K (pastBound c.H c.T C u.oldRate) b.Z u.oldRate x.path t.val x.κ (κ t)) ∧
    d.Held u cl hN hs (fun t : (box₀).box => t.val) κ e x.transfer ∧
    ∀ t : (box₀).box, ∀ i < cl.center M,
      |(g₀).loss i - (a₀).cost t.val (κ t) i| ≤
        Stage.radius s.a d.R V₁ cl.short cl.long cl.out i * (u.oldRate * weight₀ i) := by
  have hr := h.retained hc ho he
  have hh := h.history (hN := hN) (hs := hs)
    (Y₁ := (g₀).Y cl z) (Z₁ := (g₀).Z cl) (E₀ := (g₀).E cl) (κ := κ)
    hw hp hc ho he hf ha.centers ((g₀).Y_old cl z) ((g₀).Z_old cl)
    (h.E_history hr) ha.trials ha.stops
  exact ⟨hh,PacketScale.held_of_history h hr hh,fun t i hi => ((hh t).close i hi).cost⟩

end PacketShot
end Damping.Clusters.Certified
