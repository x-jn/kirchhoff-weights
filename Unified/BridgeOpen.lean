module

public import Unified.BridgeMargins
public import Unified.BridgeNear

@[expose] public section

/-! # Genuine spectral trials from the predicted centers -/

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
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

variable {X : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
  {model : Parameters cl.m (ℝ × ℝ)}

local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K X Z E₀
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame
local notation "ideal₀" => fun e (i : cl.Time e) =>
  signedPath s.P (factors z) s.frame (cl.m.kind e) i.val

namespace PacketScale

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem AtPlan.open_packets (h : d.AtPlan u B C) (hr : u.Clear d.R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ X ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (he : ∀ i, |E₀ i - E₁| ≤ 3 * u.ψ / 4)
    (hN : 0 < cl.N)
    (hs : Stage.Schedule s.a d.R V₁ cl.short cl.long) :
    ∃ τ stop, d.Opened u B C cl box₀ hN hs τ stop := by
  let F := box₀
  have htag := u.band.chosen
  have hc := htag.2.2.2.1
  have hphys := u.fits.uniform
  have hg := h.hw.data.launch.opening
  have hH : 2 ≤ c.H := by linarith only [c.limits.lower]
  have hA : s.A ≤ c.H := by nlinarith only [s.cap,c.limits.upper]
  have hbox : F.Anchored := cl.trial_anchored
  have hrad : ∀ l j, F.rad l j = Waits.cutoff (μ/4) cl.short (cl.slotLabel l).1 :=
    fun _ _ => rfl
  have hh : ∀ i, |F.E₀ i - E₁| + F.energyRad i ≤ u.ψ :=
    h.energy (X := X) (Z := Z) hcl he
  have hmax : ∀ i, F.E₀ i + F.energyRad i ≤ c.H := by
    intro i
    have hgap := (hphys.radius.small 0 ⟨le_rfl,mul_nonneg (by norm_num) hphys.radius.pos.le⟩).gap
    linarith only [hgap,hh i,le_abs_self (F.E₀ i-E₁)]
  have henergy := Clock.trial_energy_near (B := F) hh
  have hx := h.active (Z := Z) (E₀ := E₀) hp hcl hm hin
  obtain ⟨τ,hτ,hn⟩ := cl.selected_nominal hs.apos hc (c.ideal htag) c.aperture
  have hms := h.margins hcl hn hbox hrad henergy hx
  have hbudget : FrequencyBudget s.a d.R (μ/4) s.A c.H c.T B C V₁ cl.short cl.long K
      (width K) := by
    rw [hcl]
    exact h.budget
  have hfo : Allowed cl.short cl.long (width K) cl.out := by
    rw [hcl]
    exact hp
  have hf : Sparse.FrequencyBox s.a d.R β₁ s.A s.L c.H d.ω γ V₁ cl.short cl.long := by
    rw [hcl]
    exact h.hw.frequencies d.ω h.hω
  have ht : total s.a d.R V₁ cl.long ≤ u.ψ := by
    rw [hcl]
    exact hg.rate
  have h₄ : Fourth s.a d.R (μ/4) u.ψ cl.short := by
    rw [hcl]
    exact hg.fourth
  have hq : Clock.PacketSystem.Clearance c.H c.T β₁ s.d u.ψ c.v
      (fun j : support (M+1) => Waits.freq d.R s.a j.val.1)
      (fun j => Waits.cutoff (μ/4) cl.short j.val.1) := by
    rw [hcl]
    exact hr _
  obtain ⟨stop,htr,hstop,_,hv⟩ :=
    Clock.prepared (b := F) (F := d.F) (hd := d.inside)
      (hb := beta_pos) (hβ := beta_one) (hT := c.time.le) hbudget hfo hN
      (fun _ _ => abs_one) s.cap hA c.limits.lower h.fieldCap h.timeCap h.frequencyCap
      h.energyCap d.readings.cap d.readings.active hq hn hf
      (fun n l _ => relative_error hs hs.one h.hω n l) hphys.energy s.cuts.pos hH
      hphys.radius ht h₄ hbox (fun l i => (hrad l i).le) hmax
      (fun t j _ => henergy t j) hx
  exact ⟨τ,stop,hτ,hbox,fun l i => (hrad l i).le,rfl,htr,hstop,
    fun t i hi => (hms t i hi).1,fun t i hi => (hms t i hi).2,hv,hmax⟩

end PacketScale
end Damping.Clusters.Certified
