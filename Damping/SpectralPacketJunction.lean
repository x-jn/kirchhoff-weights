module

public import Damping.SpectralPacketSlots
public import Damping.SpectralPacketSource

@[expose] public section

/-!
# A small coefficient at the single new jump

The overlap estimate uses the actual packet at the common section.
The fourth root of each omitted cutoff supplies the chronological
factor. A second fourth root pays the prescribed model allowance.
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

local notation "V₁" => s.trialU d.R
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R

variable {η : ℝ}

theorem Plan.SourceAt.omitted (h : u.SourceAt η d.R) (hw : d.AtPlan u B C)
    {i : Label} (hi : i ∉ Forecast.oldLabels K M) :
    cutoff (μ/4) S₀ i.1 ≤ allowance s.J 1 * delta (μ/4) S₀ K M := by
  have hr := hw.budget.ready
  have h₀ := (cutoff_pos (μ/4) S₀ i.1).le
  have h₁ := (h.cut i.1).trans (min_le_left ..)
  have hδ := hr.recent hr.alpha (show M/4 ≤ i.1+K+2 by
    have := mt Forecast.mem_old.mpr hi
    omega)
  have hq := Real.rpow_nonneg h₀ ((1:ℝ)/4)
  refine le_trans ?_ (mul_le_mul (h.recent i.1) hδ hq (hq.trans (h.recent i.1)))
  rw [← Real.rpow_add (cutoff_pos ..)]
  exact Real.self_le_rpow_of_le_one h₀ h₁ (by norm_num)

open Weights.Cluster (mem_retained centre reconstructed_centre Candidate assemble
  energy energy_assemble)
open Forecast.Packet (view_jump view)
namespace PacketShot.Valid

set_option maxRecDepth 4096 in
set_option maxHeartbeats 440000 in
theorem terminal_change (h : x.Valid u B C e)
    (hw : d.AtPlan u B C) (hr : u.SourceAt η d.R)
    (hl : ∀ i ∈ (d.forecast K M).old, ‖(x.terminal K).z i‖ ≤ cutoff (μ/4) S₀ i.1)
    (j : Fin M) (hj : j.val + 1 = M) :
    dist (view (d.forecast K M) (x.terminal K))
      (x.g.edgeReading x.path x.κ j.val x.cl.N) ≤
      allowance s.J 1 * delta (μ/4) S₀ K M := by
  let f := d.forecast K M
  let A := Weights.Cluster.retained M (activeAt j.val)
  have hI : f.old ⊆ support M :=
    fun _ hi => (mem_sdiff.mp (Forecast.old_passive K M hi)).1
  have hA (i : support M) (hi : i ∈ A) : i.val ∉ f.old := by
    intro hm
    have hp : i.val ∉ activeAt (M-1) := (mem_sdiff.mp (Forecast.old_passive K M hm)).2
    rw [show M-1=j.val by omega] at hp
    exact hp ((mem_retained i).mp hi)
  have hae : x.g.arc x.path x.κ x.cl.N 0 =
      assemble (x.g.point x.path x.κ x.cl.N) (x.g.error x.path x.κ x.cl.N) :=
    (x.cl.packetPath x.path x.κ).trajectory_initial x.g.elastic x.g.damping x.g.time
      (x.cl.marked x.g.start) x.g.θ x.cl.N
  have hE : energy (fun i : support M => f.ν i.val) f.β
      (x.g.point x.path x.κ x.cl.N) (x.g.error x.path x.κ x.cl.N) =
      x.cl.energyAt x.path x.cl.N := by
    rw [← energy_assemble,← hae]
    exact h.agreement.node_energy _ le_rfl
  have hc : ∀ i : support M,
      x.g.error x.path x.κ x.cl.N i (centre d.points d.radius i.val) = 0 := by
    intro i
    rw [Clock.PacketSystem.error,Candidate.errors_eq]
    exact reconstructed_centre ..
  have hH := zero_lt_one.trans c.large
  have hJ := c.calibrated.room.bound.le
  have ha := allowance_pos hJ zero_le_one
  have ha₁ : allowance s.J 1 ≤ 1 := by
    unfold allowance
    have h₁ : 0 ≤ (2+1)*s.J := by positivity
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right h₁)
  have hδ := delta_pos (μ/4) S₀ K M
  have hready := hw.budget.ready
  unfold terminal at hl ⊢
  rw [hae] at hl ⊢
  refine view_jump (ε := fun l : Label => cutoff (μ/4) S₀ l.1)
    (b := f) (A := A) (z := x.g.point x.path x.κ x.cl.N)
    (h := x.g.error x.path x.κ x.cl.N) (E := x.cl.energyAt x.path x.cl.N)
    hI hA (fun i _ => ⟨(cutoff_pos ..).le,cutoff_le_one hready.toSchedule hready.alpha i.1⟩)
    ?_ hc (show 0 ≤ 2*c.H by positivity) (fun i _ => h.trials.terminal_central x.t
      h.agreement le_rfl i) ?_ hl (mul_nonneg ha.le hδ.le)
    ((mul_le_of_le_one_left hδ.le ha₁).trans (Forecast.Packet.delta_one hready M))
    (fun _ _ hi => hr.omitted hw hi) hE (hr.shift M)
  · intro i
    exact (h.trials.inside x.t x.cl.N le_rfl i).trans
      (Forecast.Packet.tolerance_square hready hw.budget.exponent _)
  intro i hi
  have hp := x.g.passive_small x.κ h.matches_path h.small_path j (last _ _)
    (j := i) (fun hu => hi ((mem_retained i).mpr hu))
  rw [x.cl.stamp_last,hj,x.short] at hp
  exact hp

set_option maxRecDepth 4096 in
theorem next_model (h : x.Valid u B C e) (hw : d.AtPlan u B C) (hr : u.SourceAt η d.R)
    (hm : d.Model u M (x.pastData K).state) (ht : Clock.RetainedClock x.cl cl)
    (ho : Allowed cl.short cl.long (width K) cl.out) :
    ∀ j : Fin (M+1), M = j.val+1 →
      dist ((x.pastData K).model cl (Fin.last M) (UniformInverse.first _ _))
        ((x.pastData K).model cl j (last _ _)) ≤
        allowance s.J 1 * delta (μ/4) cl.short K M := by
  have hs := ht.short.symm.trans x.short
  have hl := ht.long.symm.trans x.long
  have hz (i : Label) (hi : i ∈ (d.forecast K M).old) :
      ‖(x.terminal K).z i‖ ≤ cutoff (μ/4) S₀ i.1 := by
    have ho' := ho
    rw [hs,hl] at ho'
    have hx := hm.prediction.sup (mem_Icc.mpr (ho' M)) (Nat.zero_le _) hi
    rw [Forecast.Packet.trajectory_zero] at hx
    refine hx.trans ?_
    have hε := (cutoff_pos (μ/4) S₀ i.1).le
    have h₁ := (hr.cut i.1).trans (min_le_left ..)
    rw [Forecast.sizes,pow_succ,sq]
    exact (mul_le_of_le_one_right (mul_nonneg hε hε) h₁).trans (mul_le_of_le_one_right hε h₁)
  intro j hj
  have hj' : j.val < M := by omega
  rw [(x.pastData K).model_last,(x.pastData K).model_old cl j hj',cl.stamp_first,
    Fin.val_last,Nat.sub_self,cl.stamp_last,← hj,← ht.center le_rfl,hs]
  change dist (view (d.forecast K M) ((x.pastData K).path cl 0))
    (x.g.edgeReading x.path x.κ j.val x.cl.N) ≤ _
  rw [PacketScale.PastData.path,Forecast.Packet.trajectory_zero]
  exact h.terminal_change hw hr hz ⟨j.val,hj'⟩ hj.symm

end PacketShot.Valid
end Damping.Clusters.Certified
