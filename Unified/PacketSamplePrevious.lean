module

public import Unified.PacketSampleHistory
public import Unified.BridgeScale
public import Damping.SpectralOldShot
public import Damping.SpectralPacketPrefix

@[expose] public section

/-!
# Old source readings in a new signed trial box

The side coordinates agree with the previous shot also at the common
middle on labels kept by the forecast. The other labels are charged
to the recent cutoff. No agreement of the two readings at a switch
is required.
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

variable {x : PacketShot d c p M}

local notation "g₀" => x.pastData K
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K
  (PastData.Y g₀ cl z) (PastData.Z g₀ cl) (PastData.E g₀ cl)

private theorem first_coordinate {q : ℝ × ℝ} {r : ℝ}
    (hr : r ≤ 1) (h : q ∈ closedBall (1/2000,1001/2000) (r/2)) : |q.1| ≤ 2 := by
  have hh := mem_closedBall.mp h
  rw [Prod.dist_eq,Real.dist_eq] at hh
  have hh' : |q.1-1/2000| ≤ r/2 := (max_le_iff.mp hh).1
  rw [abs_le] at hh' ⊢
  constructor <;> linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 980000 in
theorem AtPlan.previous_shift (hw : d.AtPlan u B C) (hp : u.Past C d.R)
    (hx : x.Solved u B C e) (hf : x.Follows u)
    (hc : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (ho : outgoing S₁ H₁ f = out) (he : ∀ j < M, f j = e j)
    (hb : ∀ j, f j ≤ width K)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hop : d.Opened u B C cl box₀ hN hs τ stop)
    (t : (box₀).box) (j : Fin (M+1)) (hj : j.val < M) (i : cl.Time j) :
    dist ((g₀).model cl j i) ((sys).sourceParams t.val (stop t) j i) ≤
      weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp j i) * (Stage.energyCap s.a u.κ.leading μ+1) := by
  have hr := hx.toValid.retained hc ho he
  have hS : cl.short = S₁ := congrArg Clock.short hc
  have hH : cl.long = H₁ := congrArg Clock.long hc
  have hO : cl.out = out := congrArg Clock.out hc
  have hal := hx.toValid.aligned hr
  have hhist := hx.toValid.history (hN := hN) (hs := hs) (κ := stop)
    hw hp hc ho he hb hop.centers ((g₀).Y_old cl z)
    ((g₀).Z_old cl) (hx.toValid.E_history hr) hop.trials hop.stops t
  have hbud : PastBudget s.a d.R (μ/4) c.H c.T C u.oldRate V₁ cl.short cl.long K (width K) := by
    rw [hS,hH]
    exact hp.budget
  have hcut : ∀ j, 2 * Waits.cutoff (μ/4) cl.short j ^ ((1:ℝ)/4) ≤ 1 := by
    rw [hS]
    exact hw.hw.data.data.scales.trial.quarter
  have hq : |(x.g.edgeReading x.path x.κ j.val (cl.stamp j i)).1| ≤ 2 := by
    have hh := hf.old_model hr j hj i
    rw [(g₀).model_old cl j hj i] at hh
    exact first_coordinate u.fits.budget.upper hh
  have hsmall : x.cl.Small (μ/4) x.path :=
    fun l v => (x.t.property.2.2.1.1 l v).trans (hx.radius l v)
  have hshift := hhist.source_shift (σ := Bool) (σ₀ := Bool) (p := p) (p₀ := p)
    (c := cl) (c₀ := x.cl) (M := M) (k := K)
    (b := s.a) (R := d.R) (D := fun i => spectralParam β₁ γ (d.ω i))
    (ν := d.F.windows.law (d.F.curve PacketScale.beta_one d.inside))
    (a := sys) (a₀ := x.g) (H := c.H) (V := V₁) (α := μ/4)
    (P := pastBound c.H c.T C u.oldRate) (F := b.Z) (I := u.oldRate)
    (L₀ := stageWeight d.R s.a x.cl.short x.cl.long x.cl.out (support M))
    (L := stageWeight d.R s.a cl.short cl.long cl.out (support (M+1)))
    (B := B) (C := C) (B₀ := B) (C₀ := C)
    (X₀ := x.box.box) (X := (box₀).box)
    (f₀ := fun v : x.box.box => v.val) (l₀ := x.stop) (x₀ := x.t)
    (f := fun t : (box₀).box => t.val) (l := stop) (x := t)
    (Y := (g₀).Y cl z) (Z := (g₀).Z cl) (T := (g₀).E cl)
    (μ := μ) (A := u.κ.leading) (J := u.q.J) (E := E₁)
    hx.trials hop.trials hx.agreement hr rfl hbud.ready hbud.passive hp.small hp.gap
    hbud.small hcut (x.cl.matches_box hx.anchored x.t) hsmall hal.Z_retained
    (hx.toValid.E_history hr) t rfl j hj i hq
  rw [(g₀).model_old cl j hj i,← hS,← hH,← hO]
  exact hshift

end PacketScale
end Damping.Clusters.Certified
