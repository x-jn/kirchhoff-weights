module

public import Unified.PacketBandsShot
public import Unified.PacketFutureScale
public import Unified.PacketFutureTimes
public import Unified.PacketPastJoin
public import Damping.SpectralOldPrefix

@[expose] public section

/-!
# Exterior transfer inputs attached to one nonempty shot

The moment caps and centre identities hold before solving the equations.
The trial stops supply times on the full box, while adjacent periods
agree at the solved point itself.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketShot

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Weights.Coupled (Param)
open Kirchhoff.Weights.Cluster (stageWeight)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Gevrey.Averaging (Admissible)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} (x : PacketShot d c p M)

theorem centre (y : x.box.box) :
    x.g.Centre (1/2000) γ d.ω y.val (x.stop y) s.a d.R :=
  d.centre c x.start x.θ x.schedule y.val (x.stop y)

theorem moments (h : d.AtPlan u B C) :
    x.g.Moments c.H (stageWeight d.R s.a x.cl.short x.cl.long x.cl.out (support M)) :=
  h.moments x.start x.θ x.schedule x.short x.long

variable {x}

theorem Valid.times (h : x.Valid u B C e) (y : x.box.box) (j : ℕ) (hj : j < x.cl.N) :
    Admissible b.Z (x.g.phaseTime y.val (x.stop y) j) :=
  b.packet_times u.band.chosen h.centers h.trials h.stops
    (fun _ _ => c.aperture.radius) y j hj

theorem Valid.joined (h : x.Valid u B C e) (j : ℕ) (hj : j < x.cl.N) :
    (x.periods j).curve 1 = (x.periods (j+1)).curve 0 :=
  Clock.PacketSystem.period_join (g := x.g) x.path x.κ h.agreement hj

theorem Valid.joined_prefix (h : x.Valid u B C e) {cl : Clock Bool p (M+1)}
    (hp : Clock.RetainedClock x.cl cl) (j : ℕ) (hj : j+1 < cl.center M) :
    (x.periods j).curve 1 = (x.periods (j+1)).curve 0 :=
  h.joined j (((Nat.lt_succ_self j).trans hj).trans_eq (hp.center le_rfl).symm)

end Damping.Clusters.Certified.PacketShot
