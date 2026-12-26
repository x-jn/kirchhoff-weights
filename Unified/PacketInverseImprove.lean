module

public import Unified.PacketInverseTight
public import Unified.PacketSampleSwitch
public import Unified.TrialClosure

@[expose] public section

/-!
# Tightening the error at every active coordinate

The changes of the retained variables come from the actual central
packet readings. The linear estimate uses the same two exterior lines
as the finite-dimensional solve.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Stage.Bootstrap (pureWeight EdgeDrift jumpFactor)
open Kirchhoff.Weights.Inverse (Bands BandsClose FixedEnds OnLines Orbit NodeBound OutputComparison)
open Kirchhoff.Weights.Cluster (Band Packets)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {out : ℕ → ℕ} {A V : ℝ} {t : s.TightPlan μ z A V}
    {cl : Clock Bool p (M+1)} {D₁ : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : cl.PacketSystem D₁ r ν₁}
    {v : cl.Path} {w : ℕ → Packets D₁ r → ℝ} {T : Bands cl.m S}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true

namespace TightPlan
local notation "q₀" => sys.sourceParams v w
local notation "Y₀" => Prod.fst v
local notation "O₀" => cl.report (sys.response v w)
local notation "P₀" => signedTable cl.m b₁ s.X s.frame
local notation "w₀" => pureWeight cl.m s.a R V₁ cl.short cl.long cl.out

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem AtScale.improve (h : t.AtScale u R) (hw : u.AtScale R)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : cl.Matches v) (ho : Orbit cl.m O₀ Y₀)
    (hc : BandsClose cl.m F₁ G₁ T u.θ) (hf : FixedEnds cl.m I T)
    (hon : OnLines cl.m I F₁ G₁ T (evaluate P₀ q₀) Y₀)
    (hq : ∀ e i, q₀ e i ∈ closedBall (β₁,E₁) (t.near u))
    (hd : EdgeDrift q₀ w₀ V)
    (hout : ∀ e (i i' : cl.Time e), i'.val = i.val+1 →
      OutputComparison (UniformInverse.Profile.weight (μ/4) (Wiring.external I (cl.m.kind e)) i.val)
        (Y₀ e i) (O₀ e i)
        ((signedCut s.P (cl.m.kind e)).F
          (q₀ e i,EdgeTypes.freq s.a 1 (18/5) b₁ (cl.m.kind e)) i.val (Y₀ e i))
        (w₀ e i.val * A))
    (hy : NodeBound cl.m I (μ/4) w₀ (Y₀-evaluate P₀ q₀) (rough u)) :
    NodeBound cl.m I (μ/4) w₀ (Y₀-evaluate P₀ q₀) u.D := by
  subst cl
  let cl := signedClock s.P p (M+1) S₁ H₁ out
  obtain ⟨hr,he,hmark,_,_⟩ := hw.data.data.at_clock (c := cl) rfl hp
  have hs := h.scale
  have hν : u.ν ≤ s.δ := u.inner.trans u.outer
  have hq' : ∀ e i, sys.sourceParams v w e i ∈ closedBall (β₁,E₁) u.ν := fun e i =>
    closedBall_subset_closedBall ((min_le_left ..).trans
      (half_le_self u.fits.budget.inside.le)) (hq e i)
  have hz : ∀ e i, |(sys.sourceParams v w e i).1| ≤ β₁+1 := by
    intro e i
    have h₁ := mem_closedBall.mp (hq' e i)
    rw [Prod.dist_eq] at h₁
    have h₂ := ((le_max_left ..).trans h₁).trans u.fits.budget.upper
    rw [Real.dist_eq] at h₂
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1],by linarith [(abs_le.mp h₂).2]⟩)
  have hu := t.bounds
  have hj := sys.source_switch v w (H := t.H) (A := rough u)
    (w := pureWeight cl.m s.a R V₁ S₁ H₁ out) hm
    (he.weaken hu.lipschitz hu.margin hs.gap.le) hy
    (fun _ _ => hs.control (rough_pos u).le _ _) hq' hz
    (zero_le_one.trans hu.one) hs.rate.le (by
      intro e f hef
      change Damping.Waits.incoming S₁ H₁ (e.val+1) ≤ out f.val
      rw [← hef]
      exact (hp _).1)
  have hstop := signed_stops s.room.toSectionRoom.toJointRoom.toRoom
    (zero_lt_one.trans s.grows) s.frame u.band.chosen.factor_inside
    (fun e i => closedBall_subset_closedBall hν (hq' e i)) hout
  have hh := hstop.increase (fun _ _ => (hs.radius_pos ..).le) t.cost
  have hl := hh.frozen t.plan.domains t.plan.neighborhood hu hs.rate.le hs.gap.le
    (rough_pos u) hr he (mem_closedBall_self u.fits.budget.inside.le) hq'
    (fun e i => (mem_closedBall.mp (hq e i)).trans (min_le_right ..)) hy
    (fun _ _ => h.small _ _)
  have hsel := u.band.chosen.2.2.2.1
  have hlin := h.inverse _ _ hp M
  have hpure := hs.pure_itinerary hs.rate cl.fits
  exact (Bootstrap.improve hs hp hu t.plan.constant (h.accuracy.trans (rough_ge u))
    hlin hsel.profiles.hyper_left hsel.profiles.hyper_right (relax_bands hc h.angle)
    hf ho hm.1 hon hmark hr he hq' hj hd hl hy).mono hpure h.accuracy

end TightPlan
end Damping.Clusters.Certified
