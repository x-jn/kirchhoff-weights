module

public import Damping.SpectralPacketSlots
public import Unified.TrialAssembly

@[expose] public section

/-!
# Initial inequalities of the packet fixed point

The same reference table provides the regularity and exterior
bounds on the old labels and on the first forecasted period.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast.Packet (retainedPoint initial_point)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {p M K : ℕ} [NeZero p]
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}

open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (stage_parameter_scale)
open Filter Finset

variable {c : ClockBounds s} {b : BandBounds c} {μ B C : ℝ} {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ} {cl : Clock Bool p (M+1)}
    {x : PacketShot d c p M} {g : PacketScale.PastData d K M}

open Waits (cutoff)
open Cascade.EdgeTypes
open Weights.Inverse (Joined)
open Bootstrap
open Metric
open Weights.Inverse
open Cascade.UniformInverse (first last)

namespace PacketScale.PastData

local notation "V₁" => s.trialU d.R
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame

def Next (g : PastData d K M) (cl : Clock Bool p (M+1)) (μ J : ℝ) : Prop :=
  ∀ l : Fin (M+1), M = l.val+1 →
    dist (g.model cl (Fin.last M) (first _ _)) (g.model cl l (last _ _)) ≤
      allowance J 1 * delta (μ/4) cl.short K M

def Earlier (g : PastData d K M) (cl : Clock Bool p (M+1)) (μ : ℝ) : Prop :=
  ∀ l : cl.Slot, ∀ j : l.Local cl.N, l.index j < cl.center M →
    ‖g.X (cl.slotLabel l) (l.index j)‖ ≤ cutoff (μ/4) cl.short (cl.slotLabel l).1

theorem empty_next (cl : Clock Bool p (0+1)) (J : ℝ) : (empty d K).Next cl μ J :=
  fun _ hj => (Nat.succ_ne_zero _ hj.symm).elim

theorem empty_earlier (cl : Clock Bool p (0+1)) : (empty d K).Earlier cl μ := by
  intro l j hj
  simp at hj

set_option maxHeartbeats 450000 in
set_option maxRecDepth 4096 in
theorem initial {out : ℕ → ℕ} (hm : d.Model u M g.state) (hw : d.AtPlan u B C)
    (hc : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (ho : Allowed cl.short cl.long (width K) cl.out)
    (hp : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ (g.Y cl z) ref₀ (g.model cl))
    (hq : ∀ j i, g.model cl j i ∈ closedBall (1/2000,1001/2000) (u.ν/2))
    (hchange : g.Next cl μ s.J) (hx : g.Earlier cl μ) :
    cl.Initial s.a u.radii.B₁
      (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) V₁ K
        (g.Y cl z) (g.Z cl) (g.E cl)) := by
  have hz := slot_size hm hw (congrArg Clock.short hc) (congrArg Clock.long hc) ho hx
  subst cl
  let c₀ := signedClock s.P p (M+1) S₁ H₁ out
  have hd := hw.hw.data.data
  have hs := hd.scales.base
  have hu := hd.scales.uniform
  have hL := c.calibrated.room.bound.le
  have hD := zero_le_one.trans u.accuracy
  have hb := u.fits.budget
  obtain ⟨hr,he,hmark⟩ := hd.half_reference ho hb.inside.le M
  have h₀ : JumpBound c₀.m (c₀.trialScale s.a d.R (μ/4) V₁ K)
      (modelJump c₀.m I (g.Y c₀ z)) (u.D+1) :=
    hp.forecast_jump hs.toSchedule ho hs.rate hs.gap.le hD hL hs.internal hr hmark hq
      (g.prior_joined c₀ z) hchange
  have he' := he.weaken hL (show s.J ≤ u.q.E - 1 by linarith only [u.secondary.endpoint])
    hs.gap.le
  have hy (l : c₀.Slot) : ‖l.active (g.Y c₀ z)‖ ≤ u.q.E*l.factor (μ/4) :=
    he'.actual (hp.model hs.toSchedule hD)
      (fun _ _ => (mul_le_mul_of_nonneg_right (hs.err_le _) hD).trans hs.size)
      hq l.time l.external
  let box := c₀.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) V₁ K
    (g.Y c₀ z) (g.Z c₀) (g.E c₀)
  have ht : ItineraryWeight c₀.m box.w (Real.exp box.α) (s.a*Real.exp box.α) :=
    c₀.trial_itinerary hs.toSchedule hs.rate
  refine ⟨c₀.trial_anchored,ht,hs.rate.le,SwitchBox.jump_increase (b := box) h₀ hb.source ht,
    hz,c₀.trial_shift hs.toSchedule,?_,g.E_zero c₀,
    c₀.trial_energy hs.toSchedule u.κ.leading_nonneg hu.positive⟩
  exact c₀.trial_anchor hu.damping.toReady hu.quarter hz
    (c₀.trial_cutoff hu ho hd.scales.short hy) (g.center_anchor c₀ z)

end PacketScale.PastData
end Damping.Clusters.Certified
