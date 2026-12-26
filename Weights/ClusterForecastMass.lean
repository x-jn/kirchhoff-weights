module

public import Weights.ClusterForecastHistory
public import Weights.ClusterForecastReturn

@[expose] public section

/-!
# Closing the packet estimate on all returns, including the last mark

The input for a conditional comparison is the weighted error of its
own starting point. The history estimate uses this implication, never
an assumed bound along the whole flight.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale.PastData

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Cluster (newCompact newGain)
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (timeUnit)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (inClock)
open Kirchhoff.Unified.Forecast.Packet (leg newMass)
open Finset MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {req : PacketDemand}
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}
    {g : PastData d K M} {cl : Clock Bool p (M+1)}
    {hN : 0 < cl.N}
    {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {L : ℕ → support (M+1) → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "P₀" => inClock s.a M M (d.forecastOrbit M)
local notation "Q₀" => inClock s.a M (M+1) (d.forecastOrbit (M+1))
local notation "f₀" => cl.center M + cl.out M
local notation "V₀" => s.trialU d.R
local notation "b₀" => d.forecast K M
local notation "W₀" => cl.trialWeight s.a d.R (μ/4) V₀ K
local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₀ K
  (g.Y cl z) (g.Z cl) (g.E cl)
local notation "sys₀" => d.system c cl hN (fun _ => 1) hs
local notation "ε₀" => Stage.envelope u.κ.A u.j.D μ (f₀) W₀
local notation "o₀" => leg b₀ P₀ Q₀ g.state (cl.out M)

variable {out : ℕ → ℕ} {τ : ℕ → ℝ}
    {k : (cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J (1001/2000) (s.trialU d.R) K
      (g.Y cl z) (g.Z cl) (g.E cl)).box → ℕ → d.fibers (support (M+1)) → ℝ}

local notation "cl₀" => signedClock s.P p (M+1) (s.trialS d.R) (s.trialH d.R) out
local notation "e₀" => Fin.last M

open Kirchhoff.Unified.Forecast.Packet (Origins)
open Kirchhoff.Weights.Cluster (boxFactor)
local notation "ρ₀" => timeUnit s.a d.R cl.short cl.long cl.out
set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem predicted_mass
    (hw : d.AtPlan u B C) (hc : cl = cl₀)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (ha : d.Opened u B C cl box₀ hN hs τ k)
    (hm : d.Model u M g.state) (hcl : u.Clear d.R) (hn : u.PacketNew C d.R)
    (hg : g.Aligned cl)
    (hU : newCompact c.H c.T b.Z ≤ u.κ.U)
    (hC : newGain c.H c.T c.m c.v s.A ≤ u.C) (hT : c.T ≤ u.κ.T)
    (t : (box₀).box) (hs₀ : Origins b₀ g.state (support (M+1)) u.flightSize C u.oldRate ρ₀ W₀ (cl.center M)
      ((sys₀).seedAt t.val (k t)) ((sys₀).phaseTime t.val (k t)) ((sys₀).phaseField t.val (k t))) {j : ℕ} (hj : j ∈ Icc (cl.center M) cl.N) :
    newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
      ((sys₀).error t.val (k t) j) ≤
      boxFactor s.a (u.flightBound C) (Fintype.card Letter) d.R * W₀ j := by
  have h₁ : cl.short = s.trialS d.R := congrArg Clock.short hc
  have h₂ : cl.long = s.trialH d.R := congrArg Clock.long hc
  have ht := hn.schedule h₁ h₂
  have hm' : Forecast.Packet.Model s.a d.R (μ/4) β₁ E₁ s.A b.Z (b.N*b.N) u.ξ
      V₀ cl.short cl.long K (width K) M b₀ (Metric.closedBall (β₁,E₁) s.δ)
      (d.forecastOrbit M) (d.forecastOrbit (M+1)) g.state := by
    rw [h₁,h₂]
    exact hm
  have hphys := ha.trials.physical t le_rfl u.flight_time u.flight_cap
  refine Forecast.Packet.history_estimate (a := s.a) (R := d.R) (α := μ/4) (β := β₁)
    (H := c.H) (T := c.T) (F := b.Z) (C := C) (J := u.oldRate) (A := u.κ.A)
    (G := u.j.D) (μ := μ) (U := V₀) (S := cl.short) (V := cl.long)
    (K := K) (W := width K) (M := M) (p := cl.out) (D := d.points)
    (I := support (M+1)) (b := b₀) (s := g.state) (P := P₀) (Q := Q₀)
    (T₁ := (sys₀).phaseTime t.val (k t)) (d := (sys₀).phaseField t.val (k t))
    (z := (sys₀).seedAt t.val (k t)) (h := (sys₀).error t.val (k t)) ht hp u.band.positive
    rfl rfl hs₀ (fun n hn' => hm'.regular (mem_Icc.mpr (hp M)) hn'.le) hphys
    (fun i _ => (sys₀).error_deviations t.val (k t) hphys (fun _ _ => rfl))
    (fun l hl => (ha.trials.scale t).centre ⟨l,hl⟩)
    (fun l _ => ha.trials.seedAt_bound t l) ?_ (mem_Icc.mp hj)
  intro i hi hh
  have hal := predicted_return (g := g) hw hc hp ha hm hcl hn hg hU hC hT t (j := i)
    (mem_Ico.mpr hi) hh
  exact (sys₀).field_alignment (b := b₀) (i := i) (z := t.val) (k := k t) rfl hal

set_option maxRecDepth 4096 in
set_option warningAsError true in
set_option maxHeartbeats 600000 in
theorem predicted_edge
    (hw : d.AtPlan u B C) (hc : cl = cl₀)
    (hp : Allowed cl.short cl.long (width K) cl.out)
    (ha : d.Opened u B C cl box₀ hN hs τ k)
    (hm : d.Model u M g.state) (hcl : u.Clear d.R) (hn : u.PacketNew C d.R)
    (hg : g.Aligned cl)
    (hU : newCompact c.H c.T b.Z ≤ u.κ.U)
    (hC : newGain c.H c.T c.m c.v s.A ≤ u.C) (hT : c.T ≤ u.κ.T)
    (hs₀ : ∀ t : (box₀).box, Origins b₀ g.state (support (M+1)) u.flightSize C u.oldRate ρ₀ W₀ (cl.center M)
      ((sys₀).seedAt t.val (k t)) ((sys₀).phaseTime t.val (k t)) ((sys₀).phaseField t.val (k t))) :
    (∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
        ((sys₀).error t.val (k t) j) ≤ W₀ j) ∧
    (∀ t : (box₀).box, ∀ i : cl.Time e₀,
      dist (g.model cl e₀ i) ((sys₀).sourceParams t.val (k t) e₀ i) ≤
        W₀ (cl.stamp e₀ i) * (Stage.energyCap s.a u.κ.leading μ+1)) ∧
    ∀ t : (box₀).box, ∀ j ∈ Ico (cl.center M) cl.N,
      PacketLoss.Alignment (I := support (M+1)) b₀ (o₀ (j-cl.center M))
        ((sys₀).arc t.val (k t) j) (activeAt M)
        ((sys₀).phaseTime t.val (k t) j) (ε₀ j) := by
  have h₁ : cl.short = s.trialS d.R := congrArg Clock.short hc
  have h₂ : cl.long = s.trialH d.R := congrArg Clock.long hc
  have ht := hn.schedule h₁ h₂
  have hh (t : (box₀).box) (j : ℕ) (hj : j ∈ Icc (cl.center M) cl.N) :
      newMass b₀ (support (M+1)) (g.path cl (j-cl.center M))
        ((sys₀).error t.val (k t) j) ≤ W₀ j :=
    (predicted_mass (g := g) hw hc hp ha hm hcl hn hg hU hC hT t (hs₀ t) hj).trans
      (mul_le_of_le_one_left (ht.ready.weight_pos ..).le ht.small)
  refine ⟨fun t j hj => hh t j (Ico_subset_Icc_self hj),?_,?_⟩
  · intro t i
    exact predicted_reading (g := g) ha hm hcl hn hg h₁ h₂ hp t i
      (hh t _ (mem_Icc.mpr ⟨(cl.stamp_mem e₀ i).1,cl.stamp_le _ _⟩))
  intro t j hj
  exact predicted_return (g := g) hw hc hp ha hm hcl hn hg hU hC hT t hj
    (hh t j (Ico_subset_Icc_self hj))

end Damping.Clusters.Certified.PacketScale.PastData
