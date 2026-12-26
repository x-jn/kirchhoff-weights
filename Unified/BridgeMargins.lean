module

public import Unified.BridgeScale

@[expose] public section

/-! # Lower bounds for both readings of the recovered low velocity -/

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

open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix)
open Metric Filter

variable {d : PacketScale s U w} {cl : Clock Bool p (M+1)} {out : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

namespace PacketScale

open Kirchhoff.Unified.Stage.Restore.Clock
open Damping.Transfer.Modal (relative)
variable {τ : ℕ → ℝ} {F : cl.Box}

local notation "ref₁" => fun e (i : cl.Time e) =>
  signedPath s.P (factors z) s.frame (cl.m.kind e) i.val
local notation "η₁" => localFreq s.a 1 (18/5) (factors z)

set_option maxRecDepth 4096 in
theorem AtPlan.margins (h : d.AtPlan u B C)
    (hcl : cl = signedClock s.P p (M+1) S₀ H₁ out)
    (hn : cl.Nominal β₁ E₁ s.d c.H η₁ (fun _ => 1) (fun _ => c.T) τ
      (fun _ => c.d) (fun _ => c.v) ref₁)
    (hanchor : F.Anchored)
    (hcap : ∀ l j, F.rad l j = Waits.cutoff (μ/4) cl.short (cl.slotLabel l).1)
    (he : ∀ t : F.box, ∀ j, |cl.energyAt t.val j - E₁| ≤ u.ψ)
    (hx : ∀ t : F.box, ∀ e (i : cl.Time e), ‖t.val.1 e i - (ref₁) e i‖ ≤ u.ψ) :
    ∀ t : F.box, ∀ j ≤ cl.N,
      s.d^2/2 ≤ cl.margin β₁ t.val j ∧ s.δ^2/2 ≤ cl.margin β₁ t.val j := by
  have hf : Sparse.FrequencyBox s.a d.R β₁ s.A s.L c.H d.ω γ V₁ cl.short cl.long := by
    rw [hcl]
    exact h.hw.frequencies d.ω h.hω
  have ho : Opening s.a d.R (μ/4) u.ψ u.q.J u.D (Stage.energyCap s.a u.κ.leading μ)
      V₁ cl.short cl.long := by
    rw [hcl]
    exact h.hw.data.launch.opening
  have hs := (hf.boxes (M+1) 0).schedule
  have ha := fun n l (_ : l ∈ activeAt n) => relative_error hs hs.one h.hω n l
  have hu := u.fits.uniform
  have hc := u.band.chosen.2.2.2.1
  intro t j hj
  obtain ⟨e,i,rfl⟩ := cl.locate_node hj
  have hm := cl.matches_box hanchor t
  have hsmall := cl.small_box t hcap
  refine ⟨hn.margin_at hf ha hu.energy s.cuts.pos hu.radius ho.rate ho.fourth hm hsmall
    e i abs_one (he t _) (hx t e i) (cl.selected_margin hc s.cuts.pos e i),?_⟩
  let i₀ : cl.Time e := ⟨0,by omega,by omega⟩
  let i₁ : cl.Time e := ⟨1,by omega,by omega⟩
  obtain ⟨_,_,href⟩ := hn e i₀ i₁ rfl
  have hband := physical_band hf e.isLt href.ideal (ha _)
  have hn' := near_input ho.fourth hm hsmall β₁ 1 e i ((ref₁) e i)
    ((hs.err_le _).trans ho.rate) (he t _) (hx t e i)
  exact margin_of_windows (c := cl) (e := e) (i := i) (z := t.val)
    hc c.calibrated.room hs.apos u.band.chosen.factor_inside hu hn' hband

end PacketScale
end Damping.Clusters.Certified
