module

public import Unified.PacketSampleTerminal
public import Unified.PacketSampleCompare
public import Unified.PacketSampleLift
public import Unified.PacketSampleRetained

@[expose] public section

/-!
# Parameter displacement on the retained prefix

The old history supplies central estimates only strictly before its
last middle. The terminal argument uses the small recent labels on
the incoming side of that middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (cutoff le_freq)
open Damping.Clusters.Narrow (tolerance_le_cutoff)

variable {σ σ₀ : Type} {p p₀ M k : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p (M+1)} {c₀ : Clock σ₀ p₀ M}
    {b R : ℝ} {D : Label → Param}
    {ν : ∀ i, Measure (Band (D i) (Damping.Waits.freq R b i.1))}
    [∀ i, IsProbabilityMeasure (ν i)]
    {a : c.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1)
      (law ν (support (M+1)))}
    {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => Damping.Waits.freq R b j.val.1)
      (law ν (support M))}
    {V : ℕ → ℝ} {α P F I H : ℝ}
variable {y : c.Path} {y₀ : c₀.Path}
    {l : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1))
      (support (M+1)) → ℝ}
    {l₀ : ℕ → Extension.Family (fun j => Band (D j) (Damping.Waits.freq R b j.1))
      (support M) → ℝ}

set_option maxHeartbeats 500000 in
theorem OldHistory.old_displacement (h : OldHistory a₀ a α V k P F I y₀ y l₀ l)
    (hc : RetainedClock c₀ c) (hβ : a₀.β = a.β)
    (hr : Ready b R α V c.short c.long k) (hm : Loss.Moments b R α 2 c.short)
    (hα : 2*α ≤ R) (hH : 0 ≤ H)
    (hR : 4*(4+2*sourceGap I H+2*(2*H)) ≤ R)
    (hsmall : boxFactor b P (Fintype.card Letter) R ≤ 1)
    (e : Fin (M+1)) (he : e.val < M) (i : c.Time e)
    (hb : ∀ j, ‖a₀.point y₀ l₀ (c.stamp e i) j‖ ≤ 2*H)
    (hb' : ∀ j, ‖a.point y l (c.stamp e i) j‖ ≤ 2*H)
    (hf : ∀ j, ‖a₀.error y₀ l₀ (c.stamp e i) j‖ ≤
      tolerance (Damping.Waits.freq R b j.val.1))
    (hg : ∀ j, ‖a.error y l (c.stamp e i) j‖ ≤
      tolerance (Damping.Waits.freq R b j.val.1))
    (hp : ∀ j : support (M+1), j ∉ packetActive e →
      let s := c.stamp e i
      let x := a₀.pointAt y₀ l₀ j.val s
      let z := a.point y l s j
      ‖x‖ ≤ cutoff α c.short j.val.1 ∧ ‖z‖ ≤ cutoff α c.short j.val.1 ∧
      ‖x-z‖ ≤ c.trialWeight b R α V k s)
    {E : ℝ}
    (hE : |energy (law ν (support M)) a₀.β
      (a₀.point y₀ l₀ (c.stamp e i)) (a₀.error y₀ l₀ (c.stamp e i)) -
      energy (law ν (support (M+1))) a.β
        (a.point y l (c.stamp e i)) (a.error y l (c.stamp e i))| ≤
      E * c.trialWeight b R α V k (c.stamp e i))
    (hq : |(a₀.edgeReading y₀ l₀ e.val (c.stamp e i)).1| ≤ 2) :
    dist (a₀.edgeReading y₀ l₀ e.val (c.stamp e i)) (a.sourceParams y l e i) ≤
      c.trialWeight b R α V k (c.stamp e i) * (E+1) := by
  let s := c.stamp e i
  let w := c.trialWeight b R α V k s
  let x := base (support M) (support (M+1)) (a₀.point y₀ l₀ s)
  let f := lift (Ω := fun j => Band (D j) (Damping.Waits.freq R b j.1))
    (support M) (support (M+1)) (a₀.error y₀ l₀ s)
  let ε (j : support (M+1)) := cutoff α c.short j.val.1
  have hs : s ≤ c.center M := (c.stamp_mem e i).2.trans (c.strict.monotone he)
  have hw : 0 ≤ w := (hr.weight_pos ..).le
  have hT : 1 ≤ sourceGap I H := sourceGap_one hH
  have hε (j : support (M+1)) : tolerance (Damping.Waits.freq R b j.val.1) ≤ ε j :=
    tolerance_le_cutoff hr (by linarith only [hα,hr.alpha]) j.val
  have hxt (j : support (M+1)) : ‖f j‖ ≤ tolerance (Damping.Waits.freq R b j.val.1) := by
    unfold f
    by_cases hj : j.val ∈ support M
    · rw [Extension.lift_in _ _ hj]
      exact hf ⟨_,hj⟩
    rw [Extension.lift_out _ _ hj,norm_zero]
    exact (tolerance_pos _).le
  have hA : a₀.edgeReading y₀ l₀ e.val (c.stamp e i) =
      Weights.Cluster.parameters (law ν (support (M+1))) (packetActive e) a.β x f := by
    rw [packetActive_eq,edgeReading,hβ]
    exact (Extension.lift_parameters ν hc.inclusion (active_subset he) ..).symm
  have hp' (j : support (M+1)) (hj : j ∉ packetActive e) :
      ‖x j‖ ≤ ε j ∧ ‖a.point y l (c.stamp e i) j‖ ≤ ε j ∧
        ‖x j - a.point y l (c.stamp e i) j‖ ≤ w := by
    have hx : x j = a₀.pointAt y₀ l₀ j.val s := by
      unfold x
      by_cases hu : j.val ∈ support M
      · rw [Extension.base_in _ _ hu,pointAt,dite_eq_left hu]
      rw [Extension.base_out _ _ hu,a₀.pointAt_off _ _ _ hu]
    rw [hx]
    exact hp _ hj
  rw [hA] at hq ⊢
  rw [sourceParams]
  refine parameters_change _ hr.rpos (zero_le_one.trans hT) (by positivity) hw
    (hr.trial_weight_small (c.stamp_le e i)) hR hb'
    (fun j => (hxt j).trans (hε j)) (fun j => (hg j).trans (hε j))
    (fun _ => cutoff_le_one hr.toSchedule hr.alpha _) ?_ hp' ?_ ?_ ?_ hq
  · intro j
    by_cases hj : j ∈ packetActive e
    · have hu : ‖x j‖ ≤ 2*H := by
        unfold x
        have hmj := active_subset he (mem_packetActive.mp hj)
        rw [Extension.base_in _ _ hmj]
        exact hb ⟨_,hmj⟩
      refine hr.active_correction hα hH he (c.stamp_mem e i).2 (mem_packetActive.mp hj)
        (hxt j) (norm_nonneg _) ((norm_sub_le ..).trans ?_) ?_
      · linarith only [hu,hb' j]
      exact fun ht => (h.close _ ht).points j
    exact mul_le_mul ((hxt j).trans (hε j))
      ((hp' j hj).2.2.trans (le_mul_of_one_le_left hw hT))
      (norm_nonneg _) (cutoff_pos ..).le
  · rw [Finset.mul_sum]
    have hh : ∑ j : support (M+1),
        Damping.Waits.freq R b j.val.1 * cutoff α c.short j.val.1 ≤ 1 := by
      linarith only [passive_moment_bound hr.toSchedule hm (support (M+1))]
    exact (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
      (le_freq hr.rpos.le hr.growth.le j.val.1) (cutoff_pos ..).le)).trans hh
  · rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
      (le_freq hr.rpos.le hr.growth.le j.val.1) (norm_nonneg _))).trans
      ((h.mass s hs).trans (mul_le_of_le_one_left hw hsmall))
  unfold x f
  rw [Extension.lift_energy ν hc.inclusion]
  rw [hβ] at hE
  exact hE

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
