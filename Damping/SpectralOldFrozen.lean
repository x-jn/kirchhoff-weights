module

public import Damping.SpectralOldShot

@[expose] public section

/-! # Frozen active coordinates on a retained trial -/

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

private theorem drop_middle {a e j f w : ℝ}
    (h : a + j*w + f ≤ (e+j+2)*w) : a + 0 + f ≤ (e+0+2)*w := by
  linarith only [h]

open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Cluster (spectralParam)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (OldStep oldGap activeSet trial_reading stage_step)

variable {Y₁ : cl.State} {Z₁ : cl.SideValues} {E₀ : Energy cl.N}
    {τ : ℕ → ℝ}

variable {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem Valid.frozen (h : x.Valid u B C e) (hw : d.AtPlan u B C) (hp : u.Past C d.R)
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
    (t : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K Y₁ Z₁ E₀).box) (i : ℕ) (hi : i < x.cl.N) :
    OldStep (D := fun j => spectralParam (1/2000 : ℝ) γ (d.ω j))
      (ν := d.F.windows.law (d.F.curve PacketScale.beta_one d.inside))
      x.g (d.system c cl hN (fun _ : ℕ => (1 : ℝ)) hs)
      (activeSet cl i) (stageWeight d.R s.a cl.short cl.long cl.out (support (M+1)) i)
      c.H (μ/4) (energyCap s.a u.κ.leading μ) u.q.J
      (cl.trialWeight s.a d.R (μ/4) (s.trialU d.R) K i)
      (s.d/2) s.A (Stage.radius s.a d.R (s.trialU d.R) cl.short cl.long cl.out i)
      x.path t.val x.κ i ∧
    oldGap (D := fun j => spectralParam (1/2000 : ℝ) γ (d.ω j))
      (r := fun j => Waits.freq d.R s.a j.1)
      (ν := d.F.windows.law (d.F.curve PacketScale.beta_one d.inside))
      x.g (d.system c cl hN (fun _ : ℕ => (1 : ℝ)) hs)
      (activeSet cl i) (stageWeight d.R s.a cl.short cl.long cl.out (support (M+1)) i)
      0 x.path t.val x.κ (κ t) i ≤ (energyCap s.a u.κ.leading μ+0+2) *
        cl.trialWeight s.a d.R (μ/4) (s.trialU d.R) K i := by
  have hS : cl.short = (s.trialS d.R) := congrArg Clock.short hc
  have hW : cl.long = (s.trialH d.R) := congrArg Clock.long hc
  have hbudget : FrequencyBudget s.a d.R (μ/4) s.A c.H c.T B C (s.trialU d.R) cl.short cl.long
      K (width K) := by rw [hS,hW]; exact hw.budget
  have hprev : PastBudget s.a d.R (μ/4) c.H c.T C u.oldRate (s.trialU d.R) cl.short cl.long
      K (width K) := by rw [hS,hW]; exact hp.budget
  have hclear := hp.clearance M
  rw [← x.short] at hclear
  have hret := h.retained hc ho he
  have hread := trial_reading (A := u.κ.leading) (E := 1001/2000) (μ := μ)
    (Y := Y₁) (Z := Z₁) (T := E₀) (z₀ := x.path)
    (g := x.g) (κ₀ := x.κ) hret hbudget.ready u.q.hJ hY hZ hE t hi (h.passive i hi)
  have hstep := stage_step (κ₀ := x.κ) (A := u.κ.leading) (μ₀ := μ)
    (hb := PacketScale.beta_pos) (hβ := PacketScale.beta_one) (hT := c.time.le)
    (hd := d.inside) (hN := hN) (hN₀ := x.start) (hs₀ := x.schedule)
    (θ := fun _ => 1) (θ₀ := x.θ) (F := d.F) hbudget hret
    (fun i _ => congrFun h.sign i) hi s.cap c.ratio d.readings.cap d.readings.active hclear
    (h.margin i hi.le) (h.passive i hi) hread
  refine ⟨hstep,?_⟩
  have hist := h.history hw hp hc ho he hf hτ hY hZ hE q ht t
  have hw' : 0 ≤ cl.trialWeight s.a d.R (μ/4) (s.trialU d.R) K i := (hbudget.ready.weight_pos ..).le
  have hmass := (hist.mass i (hi.trans_eq (hret.center le_rfl)).le).trans
    (mul_le_of_le_one_left hw' hprev.small)
  have hgap := hstep.read.gap hbudget.ready hprev.passive hbudget.exponent hw'
    (fun j => ⟨hstep.bounds.one j,hstep.weights j⟩) hmass
  unfold oldGap at hgap ⊢
  exact drop_middle hgap

end PacketShot
end Damping.Clusters.Certified
