module

public import Unified.PacketSampleTrial
public import Unified.PacketBandsScale

@[expose] public section

/-!
# Pointwise cost of the moving signed sample

The estimate applies to either reading at an interior switch and
includes the incoming terminal reading.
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

open Damping.Arcs (ceiling ceiling_ge activeCoeff_nonneg)
open Damping.Transfer (alignmentPrice samplePrice_two)

theorem ClockBounds.sampleGain_nonneg (c : ClockBounds s) : 0 ≤ c.sampleGain := by
  have h₀ := zero_le_one.trans c.large.le
  have h := h₀.trans (ceiling_ge h₀)
  have hp : 0 ≤ alignmentPrice (ceiling c.H) c.T c.v :=
    mul_nonneg (add_nonneg zero_le_one h)
      ((activeCoeff_nonneg h c.time.le).trans (le_max_right ..))
  exact mul_nonneg (mul_nonneg hp
    (zero_le_two.trans (samplePrice_two h (mul_pos two_pos c.calibrated.room.positive))))
    (zero_le_one.trans (le_max_left ..))

namespace PacketScale

open MeasureTheory
open Kirchhoff.Weights.Cluster (stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Cascade.EdgeTypes (I)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift pureWeight)
open Damping.Transfer.Modal (PacketSample)

variable {B C : ℝ} {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {t : PacketSample cl s.X (factors z) (closedBall anchor u.ν)}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
theorem AtPlan.sample_gap (h : d.AtPlan u B C)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ Y₀ ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall anchor (u.ν/2))
    (hd : EdgeDrift model (pureWeight cl.m s.a d.R V₁ cl.short cl.long cl.out) b.drift)
    (x : (box₀).box) (stop : ℕ → d.fibers (support (M+1)) → ℝ)
    (hshift : ∀ e (i : cl.Time e),
      dist (model e i) ((sys).sourceParams x.val stop e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (hY : t.Y = x.val.1) (hparams : t.params = (sys).sourceParams x.val stop) :
    ∀ e i, t.gap e i ≤ Stage.radius s.a d.R V₁ cl.short cl.long cl.out (cl.stamp e i) *
      Bootstrap.coarse s.a μ u.κ.leading u.D u.q.J s.J := by
  subst cl
  let c₀ := signedClock s.P p (M+1) S₁ H₁ out
  obtain ⟨hr,_,_,_,_⟩ := h.hw.data.data.at_clock (c := c₀) rfl hp
  have hq := (h.hw.data.data.scales.trial.packet_bound (c := c₀)
    (t := x) hm hin hr hshift).2
  have hb := (zero_le_one.trans u.accuracy).trans
    (Bootstrap.coarse_ge (zero_lt_one.trans s.grows) u.band.positive u.κ.leading_nonneg
      u.q.hJ c.calibrated.room.bound.le u.D)
  intro e i
  change ‖t.Y e i - Bootstrap.evaluate (signedTable c₀.m (factors z) s.X s.frame)
    t.params e i‖ ≤ _
  rw [hY,hparams]
  have hw := (hs.radius_pos c₀.out (c₀.stamp e i)).le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hw hb)).mpr
  intro j
  exact (hq e i j).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hw (UniformInverse.Profile.weight_le h.budget.ready.alpha.le _ _ _)) hb)

end PacketScale
end Damping.Clusters.Certified
