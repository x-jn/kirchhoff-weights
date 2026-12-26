module

public import Unified.PacketInverseSolve
public import Unified.PacketBandsSolved

@[expose] public section

/-!
# Recording the physical packet solution for the next extension
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters evaluate Prefix)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
open Kirchhoff.Weights.Cluster (spectralParam stageWeight)
open Kirchhoff.Weights.Inverse (Energy)
open Metric MeasureTheory Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Inverse (Shots threshold)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {e out : ℕ → ℕ} {τ : ℕ → ℝ}
    {cl : Clock Bool p (M+1)} {model : Parameters cl.m (ℝ × ℝ)}
    {Y₀ : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
    {hN : 0 < cl.N} {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "b₁" => factors z
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P b₁
local notation "F₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B false
local notation "G₁" => periodTable β₁ E₁ s.a 1 (18/5) b₁ s.M.y s.M.B true
local notation "ref₀" => signedTable cl.m b₁ s.X s.frame
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K Y₀ Z E₀
local notation "sys" => d.system c cl hN (fun _ => 1) hs

local notation "X₀" => evaluate ref₀ model
local notation "L₁" => stageWeight d.R s.a cl.short cl.long cl.out (support (M+1))

def solution (d : PacketScale s U w) (c : ClockBounds s)
    (hcl : cl = signedClock s.P p (M+1) (s.trialS d.R) (s.trialH d.R) out)
    (hN : 0 < cl.N) (hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long)
    (τ : ℕ → ℝ) (F : cl.Box) (stop : F.box → ℕ → d.fibers (support (M+1)) → ℝ)
    (t : F.box) (z : Param p) : PacketShot d c p (M+1) where
  cl := cl
  fixed := by
    have ho : cl.out = out := congrArg Clock.out hcl
    rw [ho]
    exact hcl
  start := hN
  schedule := hs
  θ := fun _ => 1
  τ := τ
  box := F
  stop := stop
  t := t
  target := evaluate (signedTable cl.m (factors z) s.X s.frame)
    ((d.system c cl hN (fun _ => 1) hs).sourceParams t.val (stop t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem AtPlan.solve (hw : d.AtPlan u B C)
    (he : ∀ j, e j ≤ width K) (hclock : Weights.Phase.outgoing S₁ H₁ e = out)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ Y₀ ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2))
    (hinit : cl.Initial s.a u.radii.B₁ box₀)
    {stop : (box₀).box → ℕ → d.fibers (support (M+1)) → ℝ}
    (hq : (sys).Trials (fun t : (box₀).box => t.val) stop L₁ c.H B C)
    (hstop : (sys).Stops (fun t : (box₀).box => t.val) τ (fun _ => c.d) (fun _ => c.v) stop)
    (hsmall : ∀ i < cl.N, (sys).speed i *
      (3 * Weights.Cluster.tolerance (d.radius (cl.marked (sys).start (i+1)))) ≤ c.v)
    (hτ : cl.Centers s.P b₁ s.frame τ)
    (hmargin : ∀ t : (box₀).box, ∀ i ≤ cl.N, s.d^2/2 ≤ cl.margin β₁ t.val i)
    (hband : ∀ t : (box₀).box, PreparedBands route₀ S₁ H₁ e K (M+1)
      ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) u.q.B u.q.c u.θ μ)
    (ht : ∀ t : (box₀).box, Passive.PacketData u.q (μ/4) μ S₁ H₁ e K (M+1)
      ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) ((sys).phaseTime t.val (stop t)) route₀)
    (hold : ∀ t : (box₀).box,
      PassivePrefix cl u.q s.a d.R (μ/4) μ V₁ e K route₀ F₁ G₁ Y₀ Z
        ((sys).phaseTrace β₁ γ d.ω t.val (stop t)) ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)) ∧
      PrefixLines cl u.q s.a d.R (μ/4) μ V₁ e K route₀ u.θ F₁ G₁ Y₀ X₀
        ((sys).external s.a d.R β₁ γ d.ω t.val (stop t)))
    (hnew : ∀ (t : (box₀).box) (i : cl.Slot), i.future = true → (cl.slotLabel i).1+K+3 ≤ M/4 →
      Passive.NewComparison u.q s.a d.R (μ/4) μ V₁ S₁ H₁ out K M (cl.slotLabel i).1 cl.N
        ((sys).external s.a d.R β₁ γ d.ω t.val (stop t) (cl.slotLabel i))
        ((sys).exponent t.val (stop t) i) (i.model (Z i)))
    (hshift : ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      dist (model e i) ((sys).sourceParams t.val (stop t) e i) ≤
        weight s.a d.R (μ/4) V₁ S₁ H₁ out K M (cl.stamp e i) * (Stage.energyCap s.a u.κ.leading μ+1))
    (hshot : ∀ t : (box₀).box, Shots cl.m I (EdgeTypes.derivatives s.P b₁ s.frame)
      (box₀).α (box₀).w Y₀ t.val.1 (cl.report ((sys).response t.val (stop t)))
      u.radii.H₂ u.radii.B₁ (threshold u.radii.H₂ u.q.J))
    (heb : ∀ t : (box₀).box, (box₀).EnergyBounds
      (energyUpdate (box₀).E ((sys).cost t.val (stop t)) cl.N)) :
    ∃ t : (box₀).box, (d.solution c hcl hN hs τ box₀ stop t z).Solved u B C e := by
  obtain ⟨t,hfix,_,hag⟩ := hw.hw.packet_solve («sys» := sys) (stop := stop) hw.hω he
    hclock hp hcl hm hin hinit hq hstop hsmall
    (fun t => d.centre c hN (fun _ => 1) hs t.val (stop t))
    hband ht hold hnew hshift hshot heb
  let x := d.solution c hcl hN hs τ box₀ stop t z
  have ho : cl.out = out := congrArg Clock.out hcl
  have hx : x.Valid u B C e :=
    ⟨hclock.trans ho.symm, rfl, hinit.anchored, fun _ _ => le_rfl, rfl,
      hτ, hq, hstop, hmargin t, hag⟩
  exact ⟨t, hx.solved hw he (hband t) (ht t)
    (X := fun y => evaluate ref₀ ((sys).sourceParams y.val (stop y))) rfl rfl hfix⟩

end Damping.Clusters.Certified.PacketScale
