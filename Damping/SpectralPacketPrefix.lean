module

public import Damping.SpectralPacketAnchors
public import Damping.SpectralPacketFollows
public import Unified.PacketInverseParameters
public import Unified.PacketBandsReindex
public import Unified.PacketForecastSwitch
public import Unified.RetimingBound

@[expose] public section

/-!
# The old node estimate in the extended packet clock

The old marked section is transported as an entire physical reading.
Its target is evaluated at the old incoming or outgoing parameters
according to the edge in question. The appended edge has zero model
error by definition.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse (NodeBound Times)
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast.Packet (retainedPoint initial_point)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {p M K : ℕ} [NeZero p]
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}

open Kirchhoff.Unified.Stage.Bootstrap (Prefix evaluate pureWeight)
open Metric

omit [NeZero p] in
private theorem transport_bound
    {L L' : UniformInverse.Layout (EdgeTypes.K p Bool) (Fin M)}
    {w₀ w₁ : Fin M → ℤ → ℝ} {v y : L.States S} {v' y' : L'.States S}
    {α D : ℝ} (hm : L' = L) (hx : HEq v' v) (hy : HEq y' y)
    (hw : ∀ e (i : Times L e), w₁ e i.val = w₀ e i.val)
    (h : NodeBound L I α w₀ (v-y) D) :
    NodeBound L' I α w₁ (v'-y') D := by
  subst L'
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  intro e i j
  rw [Weights.Inverse.width, hw e i]
  exact h e i j

variable {c : ClockBounds s} {b : BandBounds c} {μ B C : ℝ} {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ} {cl : Clock Bool p (M+1)}
    {x : PacketShot d c p M} {g : PacketScale.PastData d K M}

local notation "V₁" => s.trialU d.R
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame

theorem PacketScale.PastData.last_eq (g : PacketScale.PastData d K M)
    (cl : Clock Bool p (M+1)) (z : Param p) :
    g.Y cl z (Fin.last M) =
      evaluate (signedTable cl.m (factors z) s.X s.frame) (g.model cl) (Fin.last M) := by
  funext i k
  rw [g.Y_last,evaluate,g.model_last]
  rfl

namespace PacketShot

set_option maxRecDepth 4096 in
theorem Solved.prefix (h : x.Solved u B C e) (hf : x.Follows u)
    (hr : Clock.Retiming x.cl cl.previous) :
    Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ ((x.pastData K).Y cl z) ref₀ ((x.pastData K).model cl) := by
  let g := x.pastData K
  have hy : (fun j : Fin M => g.Y cl z j.castSucc) = (hr.path x.path).1 :=
    h.toValid.reindexed hr (g.Y_old cl z)
  have hx : (fun j : Fin M => evaluate ref₀ (g.model cl) j.castSucc) =
      hr.reindexState x.target := by
    rw [h.target_eq]
    exact Clock.PacketSystem.retained_evaluate (g := x.g) (z := x.path) (κ := x.κ)
      (model := g.model cl) hr (signedValue (factors z) s.X s.frame)
      (fun j => g.model_old cl j.castSucc j.isLt)
  refine ⟨?_,g.last_eq cl z⟩
  exact transport_bound hr.m ((heq_of_eq hy).trans (hr.active x.path))
    ((heq_of_eq hx).trans (hr.reindexState_heq _))
    (hr.pureWeight_at s.a d.R (s.trialU d.R)) hf.2

theorem Follows.old_model (h : x.Follows u) (hr : Clock.RetainedClock x.cl cl)
    (j : Fin (M+1)) (hj : j.val < M) (i : cl.Time j) :
    (x.pastData K).model cl j i ∈ closedBall (1/2000,1001/2000) (u.ν/2) := by
  rw [(x.pastData K).model_old cl j hj i]
  change x.g.edgeReading x.path x.κ j.val (cl.stamp j i) ∈ _
  rw [hr.old_reading x.g x.path x.κ j hj i]
  exact h.1 _ _

end PacketShot

namespace PacketScale.PastData

theorem empty_prefix (u : Plan b μ K z) (d : PacketScale s U w) (cl : Clock Bool p (0+1)) :
    Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D (s.trialU d.R) ((empty d K).Y cl z)
      (signedTable cl.m (factors z) s.X s.frame) ((empty d K).model cl) :=
  ⟨fun i => Fin.elim0 i, (empty d K).last_eq cl z⟩

theorem inside (h : d.Model u M g.state)
    (hs : cl.short = s.trialS d.R) (hl : cl.long = s.trialH d.R)
    (ho : Allowed cl.short cl.long (Weights.Phase.width K) cl.out)
    (hq : ∀ j : Fin (M+1), j.val < M → ∀ i, g.model cl j i ∈
      closedBall (1/2000,1001/2000) (u.ν/2)) :
    ∀ j i, g.model cl j i ∈ closedBall (1/2000,1001/2000) (u.ν/2) := by
  intro j
  induction j using Fin.lastCases with
  | cast j => exact hq _ j.isLt
  | last =>
    intro i
    rw [g.model_last]
    have hh := cl.packet_relative (cl.stamp_le (Fin.last M) i)
    rw [hs,hl] at hh ho
    exact mem_closedBall.mpr ((dist_eq_norm ..).le.trans
      ((h.paths.near _ (Finset.mem_Icc.mpr (ho M)) _ hh).trans u.close))

end PacketScale.PastData
end Damping.Clusters.Certified
