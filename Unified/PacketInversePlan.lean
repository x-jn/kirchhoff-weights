module

public import Unified.PacketInverseInputs
public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# The two inverse inputs at a chosen physical scale

All radii, constants of the passive test and signed reference functions
are taken from the fixed plan.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (PassivePrefix PrefixLines)
open Kirchhoff.Weights.Inverse (Energy EndComparisons budget)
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem Plan.AtScale.packet_inputs (hw : u.AtScale R)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (he : ∀ j, e j ≤ width K) (hclock : Weights.Phase.outgoing S₁ H₁ e = out)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a R (μ/4) u.D V₁ Y ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (hz : ∀ i : cl.Slot, ∀ j, ‖Z i j‖ ≤ Damping.Waits.cutoff (μ/4) S₁ (cl.slotLabel i).1)
    {stop : (box₀).box → ℕ → Packets D₁ r → ℝ}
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
        weight s.a R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (energyCap s.a u.κ.leading μ+1)) :
    (∀ t : (box₀).box, EndComparisons cl.m I F₁ G₁ (box₀).α (box₀).w
      (cl.bandProducts e K (sys.matrix t.val (stop t))) Y
      (evaluate ref₀ (sys.sourceParams t.val (stop t))) (Weights.Inverse.budget u.radii.H₂ u.radii.B₁)) ∧
    (box₀).Caps F₁ G₁ (fun t => cl.bandProducts e K (sys.matrix t.val (stop t)))
      (fun t => evaluate ref₀ (sys.sourceParams t.val (stop t)))
      (fun t => sys.transfer t.val (stop t)) (fun t => sys.exponent t.val (stop t)) := by
  subst cl
  have hg := b.guide u.band.chosen s.r le_rfl
  exact hw.data.data.packet_inputs (c := signedClock s.P p (M+1) S₁ H₁ out) (stop := stop) u.fits.budget rfl hp u.band.large
    u.band.chosen.2.2.2.1 u.fits.radius hw.data.early hw.data.angle he hclock.symm
    hg.route hg.rate ⟨u.angle.le, le_rfl⟩ (hw.frequencies ω hω) u.secondary.endpoint
    hm hin hz hcentre hband ht hold hnew hshift

end Damping.Clusters.Certified
