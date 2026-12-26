module

public import Unified.PacketInversePlan
public import Unified.PacketInverseTarget
public import Weights.ClusterLaunch
public import Weights.ClusterSolve

@[expose] public section

/-!
# The fixed point for the actual packet return and the common matrix table
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (PassivePrefix PrefixLines)
open Kirchhoff.Weights.Inverse (Energy Shots threshold threshold_pos)
open Kirchhoff.Weights.Cluster (Band Packets)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ} {e out : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {D₁ : support (M+1) → Weights.Cluster.Param} {r : support (M+1) → ℝ}
    {ν₁ : ∀ j, Measure (Band (D₁ j) (r j))} [∀ j, IsProbabilityMeasure (ν₁ j)]
    {sys : cl.PacketSystem D₁ r ν₁} {model : Parameters cl.m (ℝ × ℝ)}
    {Y : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS R
local notation "H₁" => s.trialH R
local notation "V₁" => s.trialU R
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true
local notation "box₀" => cl.trial s.a R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y Z E₀
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "X₀" => evaluate ref₀ model

variable {L : ℕ → support (M+1) → ℝ} {B C : ℝ} {τ : ℕ → ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem Plan.AtScale.packet_solve (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : ∀ j, e j ≤ width K) (hclock : Weights.Phase.outgoing S₁ H₁ e = out)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a R (μ/4) u.D V₁ Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (hinit : cl.Initial s.a u.radii.B₁ box₀)
    {stop : (box₀).box → ℕ → Packets D₁ r → ℝ}
    (hq : sys.Trials (fun t : (box₀).box => t.val) stop L c.H B C)
    (hstop : sys.Stops (fun t : (box₀).box => t.val) τ (fun _ => c.d) (fun _ => c.v) stop)
    (hsmall : ∀ i < cl.N, sys.speed i *
      (3 * Weights.Cluster.tolerance (r (cl.marked sys.start (i+1)))) ≤ c.v)
    (hcentre : ∀ t : (box₀).box, sys.Centre β₁ γ ω t.val (stop t) s.a R)
    (hband : ∀ t : (box₀).box, PreparedBands route₀ S₁ H₁ e K (M+1)
      (sys.external s.a R β₁ γ ω t.val (stop t)) u.q.B u.q.c u.θ μ)
    (ht : ∀ t : (box₀).box, Passive.PacketData u.q (μ/4) μ S₁ H₁ e K (M+1)
      (sys.external s.a R β₁ γ ω t.val (stop t)) (sys.phaseTime t.val (stop t)) route₀)
    (hold : ∀ t : (box₀).box,
      PassivePrefix cl u.q s.a R (μ/4) μ V₁ e K route₀ F₁ G₁ Y Z
        (sys.phaseTrace β₁ γ ω t.val (stop t)) (sys.external s.a R β₁ γ ω t.val (stop t)) ∧
      PrefixLines cl u.q s.a R (μ/4) μ V₁ e K route₀ u.θ F₁ G₁ Y X₀
        (sys.external s.a R β₁ γ ω t.val (stop t)))
    (hnew : ∀ (t : (box₀).box) (i : cl.Slot), i.future = true → (cl.slotLabel i).1+K+3 ≤ M/4 →
      Passive.NewComparison u.q s.a R (μ/4) μ V₁ S₁ H₁ out K M (cl.slotLabel i).1 cl.N
        (sys.external s.a R β₁ γ ω t.val (stop t) (cl.slotLabel i))
        (sys.exponent t.val (stop t) i) (i.model (Z i)))
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) (sys.sourceParams t.val (stop t) e i) ≤
        weight s.a R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (energyCap s.a u.κ.leading μ+1))
    (hshot : ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P b₁ s.frame)
      (box₀).α (box₀).w Y t.val.1 (cl.report (sys.response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J))
    (heb : ∀ t : (box₀).box, (box₀).EnergyBounds
      (energyUpdate (box₀).E (sys.cost t.val (stop t)) cl.N)) :
    ∃ t : (box₀).box,
      (box₀).Solves F₁ G₁ (fun y => cl.report (sys.response y.val (stop y)))
        (fun y => evaluate ref₀ (sys.sourceParams y.val (stop y)))
        (fun y => cl.bandProducts e K (sys.matrix y.val (stop y)))
        (fun y => sys.transfer y.val (stop y)) (fun y => sys.exponent y.val (stop y))
        (fun y => sys.cost y.val (stop y)) t ∧
      cl.energyAt t.val 0 = (box₀).E ∧
      (cl.packetPath t.val (stop t)).Agreement sys.elastic sys.damping sys.time
        (cl.marked sys.start) sys.θ cl.N := by
  subst cl
  have hd := hw.data.data
  have hb := u.fits.budget
  have hsel := u.band.chosen.2.2.2.1
  have hs := (hd.at_clock (c := signedClock s.P p (M+1) S₁ H₁ out) rfl hp).2.2.2.1
  obtain ⟨h1,h2⟩ := (signedClock s.P p (M+1) S₁ H₁ out).selected_periods rfl hsel
  have hg := b.guide u.band.chosen s.r le_rfl
  obtain ⟨hend,hcap⟩ := hw.packet_inputs (cl := signedClock s.P p (M+1) S₁ H₁ out)
    (stop := stop) hω he hclock hp rfl hm hin hinit.passive hcentre hband ht hold hnew hshift
  have hx := hw.packet_target (cl := signedClock s.P p (M+1) S₁ H₁ out)
    (stop := stop) hp rfl hm hin hq hshift
  exact hq.solve (e := e) (K := K)
    (table := fun t => sys.external s.a R β₁ γ ω t.val (stop t))
    hinit.anchored hs hsel.profiles.hyper_left hsel.profiles.hyper_right
    hinit.calendar hinit.alpha hb.one hb.nonneg u.fits.positive hb.equality
    (threshold_pos hb.one hb.positive).le le_rfl hinit.jump hinit.passive hinit.shift
    hinit.inner hinit.first hinit.energy hg.route u.band.large u.angle.le le_rfl
    (fun t => (hcentre t).table) hband h1 h2 hx hend hshot hcap heb
    (hq.zero hstop) (hq.velocity hstop hsmall)

end Damping.Clusters.Certified
