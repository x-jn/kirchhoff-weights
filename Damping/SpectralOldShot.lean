module

public import Unified.PacketBandsPast
public import Unified.PacketFutureTimes
public import Unified.InverseOldSteps
public import Unified.RetimingHistoryGates
public import Damping.SpectralPacketPast

@[expose] public section

/-!
# A solved packet trial as the common history of the next trial

The two clocks may already disagree beyond the last retained mark.
Only earlier switch times enter the estimate.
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

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e f : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {out : ℕ → ℕ}

theorem Valid.retained_times (h : x.Valid u B C e)
    (hc : cl = signedClock s.P p (M+1) (s.trialS d.R) (s.trialH d.R) out)
    (ho : Weights.Phase.outgoing (s.trialS d.R) (s.trialH d.R) f = out)
    (he : ∀ j < M, f j = e j) {τ : ℕ → ℝ}
    (hτ : cl.Centers s.P (factors z) s.frame τ) :
    ∀ i < x.cl.N, x.τ i = τ i := by
  have hr := h.retained hc ho he
  have ht := (h.retiming hc ho he).centers h.centers
  intro i hi
  obtain ⟨l,j,k,rfl,hk⟩ := cl.locate (hi.trans_le hr.le)
  have hl : l.val < M := cl.strict.lt_iff_lt.mp
    (((cl.stamp_mem l j).1.trans_lt hi).trans_eq (hr.center le_rfl))
  exact hτ.prior_eq ht hl hk

open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Cluster (spectralParam)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (OldHistory stage_history)

variable {Y₁ : cl.State} {Z₁ : cl.SideValues} {E₀ : Energy cl.N}
    {τ : ℕ → ℝ}

variable {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem Valid.history (h : x.Valid u B C e) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hc : cl = signedClock s.P p (M+1) (s.trialS d.R) (s.trialH d.R) out)
    (ho : Weights.Phase.outgoing (s.trialS d.R) (s.trialH d.R) f = out)
    (he : ∀ j < M, f j = e j) (hf : ∀ j, f j ≤ width K)
    (hτ : cl.Centers s.P (factors z) s.frame τ)
    (hY : ∀ l : Fin (M+1), l.val < M → ∀ t j, Y₁ l t j = x.point (cl.label l t j) (cl.stamp l t))
    (hZ : ∀ l : cl.Slot, ∀ t : l.Local cl.N, l.index t < cl.center M →
      Z₁ l t = x.point (cl.slotLabel l) (l.index t))
    (hE : ∀ t : Fin (cl.N+1), t.val ≤ cl.center M → E₀ t = x.cl.energyAt x.path t.val)
    {κ : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K Y₁ Z₁ E₀).box →
      ℕ → d.fibers (support (M+1)) → ℝ}
    (q : (d.system c cl hN (fun _ : ℕ => (1 : ℝ)) hs).Trials
      (fun t : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K Y₁ Z₁ E₀).box => t.val) κ
      (stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))) c.H B C)
    (ht : (d.system c cl hN (fun _ : ℕ => (1 : ℝ)) hs).Stops
      (fun t : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K Y₁ Z₁ E₀).box => t.val)
      τ (fun _ => c.d) (fun _ => c.v) κ)
    (t : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K Y₁ Z₁ E₀).box) :
    OldHistory (b := s.a) (R := d.R) (D := fun i => spectralParam (1/2000 : ℝ) γ (d.ω i))
      (ν := d.F.windows.law (d.F.curve PacketScale.beta_one d.inside)) x.g
      (d.system c cl hN (fun _ : ℕ => (1 : ℝ)) hs)
      (μ/4) (s.trialU d.R) K (pastBound c.H c.T C u.oldRate) b.Z u.oldRate x.path t.val x.κ (κ t) := by
  have hS : cl.short = (s.trialS d.R) := congrArg Clock.short hc
  have hW : cl.long = (s.trialH d.R) := congrArg Clock.long hc
  have hO : cl.out = out := congrArg Clock.out hc
  have hbudget : FrequencyBudget s.a d.R (μ/4) s.A c.H c.T B C (s.trialU d.R) cl.short cl.long
      K (width K) := by rw [hS,hW]; exact hw.budget
  have hprev : PastBudget s.a d.R (μ/4) c.H c.T C u.oldRate (s.trialU d.R) cl.short cl.long
      K (width K) := by rw [hS,hW]; exact hp.budget
  have hallowed : Allowed cl.short cl.long (width K) cl.out := by
    rw [hS,hW,hO,← ho]
    exact Weights.Phase.common_allowed _ _ hf
  have hclear := hp.clearance M
  rw [← x.short] at hclear
  exact stage_history (F := d.F) (hb := PacketScale.beta_pos) (hβ := PacketScale.beta_one)
    (hT := c.time.le) (hd := d.inside) (c := cl) (c₀ := x.cl)
    (θ := fun _ => 1) (θ₀ := x.θ) (hN := hN) (hN₀ := x.start) (hs₀ := x.schedule)
    (Y₀ := Y₁) (Z₀ := Z₁) (E₀ := E₀) (E := 1001/2000) (κ₀ := x.stop)
    (z₀ := fun y : x.box.box => y.val) (κ := κ) (A := u.κ.leading) (μ₀ := μ)
    hbudget (h.retained hc ho he) (fun i _ => congrFun h.sign i)
    (h.retained_times hc ho he hτ) s.cap c.ratio u.q.hJ d.readings.cap d.readings.active
    hclear c.aperture.margin hprev hallowed h.trials h.stops x.t b.ceiling
    (b.packet_times u.band.chosen h.centers h.trials h.stops (fun _ _ => c.aperture.radius) x.t)
    (fun i hi => h.margin i hi.le) h.passive hY hZ hE q ht t

end PacketShot
end Damping.Clusters.Certified
