module

public import Unified.BridgeProfiles
public import Damping.SpectralPacketJunction
public import Damping.SpectralPacketInitial

@[expose] public section

/-! # The initial finite packet inequalities for a retained or empty prefix -/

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

namespace PacketScale

variable {d : PacketScale s U w}
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R


variable {e : ℕ → ℕ} {T : Label → ℕ → Directions.Op} {g : PastData d K M}

variable {cl : Clock Bool p (M+1)} {out f : ℕ → ℕ}
local notation "cl₀" => signedClock s.P p (M+1) S₁ H₁ out
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (g.Y cl z) (g.Z cl) (g.E cl)

variable {η : ℝ}

set_option maxRecDepth 4096 in
theorem Prior.junction (h : d.Prior u B C e T g)
    (hw : d.AtPlan u B C) (hR : u.SourceAt η d.R)
    (hm : d.Model u M g.state) (hc : cl = cl₀)
    (ho : Weights.Phase.outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hp : Allowed cl.short cl.long (width K) cl.out) :
    g.Next cl μ s.J ∧ g.Earlier cl μ := by
  cases h with
  | zero => exact ⟨PastData.empty_next cl _,PastData.empty_earlier cl⟩
  | step hx _ _ _ _ =>
    exact ⟨hx.toValid.next_model hw hR hm (hx.toValid.retained hc ho he) hp,
      hx.toValid.prior_slot (hx.toValid.retiming hc ho he)⟩

set_option maxRecDepth 4096 in
theorem Prior.initial (h : d.Prior u B C e T g)
    (hw : d.AtPlan u B C) (hR : u.SourceAt η d.R)
    (hm : d.Model u M g.state) (hc : cl = cl₀)
    (ho : Weights.Phase.outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hp : Allowed S₁ H₁ (width K) out) : cl.Initial s.a u.radii.B₁ box₀ := by
  obtain ⟨_,hpre,hq,_⟩ := h.profiles hw hc ho he
  have hs : cl.short = S₁ := congrArg Clock.short hc
  have hl : cl.long = H₁ := congrArg Clock.long hc
  have hf : Allowed cl.short cl.long (width K) cl.out := by
    rw [hc]
    exact hp
  obtain ⟨hchange,hx⟩ := h.junction hw hR hm hc ho he hf
  exact PastData.initial hm hw hc hf hpre (PastData.inside hm hs hl hf hq) hchange hx

end PacketScale
end Damping.Clusters.Certified
