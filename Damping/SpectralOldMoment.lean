module

public import Weights.ClusterCompare
public import Unified.StageLossDistance
public import Damping.SpectralBounds

@[expose] public section

/-!
# Passive input costs on a packet section

A single first moment pays for the old and new passive coordinates
and the width term. The remaining deviation sum is taken with one
frequency weight, uniformly over the full support.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster
open Finset MeasureTheory Set Cascade Unified.Stage
open Damping.Waits (cutoff freq_pos one_le_freq)
open Damping.Clusters.Narrow (tolerance_le_cutoff)

variable {I : Finset Label} {A : Finset I} {a R α w : ℝ} {V S W : ℕ → ℝ} {k : ℕ}
  {z y : I → Pair} {L : I → ℝ}
  {Ω : I → Type*} [∀ i, TopologicalSpace (Ω i)] [∀ i, CompactSpace (Ω i)]
  {f g : Curves Ω}

theorem passive_moment_bound (h : Schedule a R V S W)
    (hm : Loss.Moments a R α 2 S) (I : Finset Label) :
    3 * ∑ j : I, Damping.Waits.freq R a j.val.1 * cutoff α S j.val.1 ≤ 1 := by
  let p := fun n => Damping.Waits.freq R a n * cutoff α S n
  have hp (l : ℕ) : 0 ≤ p l := mul_nonneg (freq_pos h.rpos h.apos l).le (cutoff_pos ..).le
  have hs := Loss.sum_labels p hp (fun i (hi : i ∈ I) => mem_image_of_mem Prod.fst hi)
  rw [← sum_coe_sort] at hs
  have ha : 0 ≤ ∑ l ∈ I.image Prod.fst, p l := sum_nonneg fun _ _ => hp _
  change 3 * ∑ j : I, p j.val.1 ≤ 1
  have hb : 4 * (2:ℝ) * ∑ l ∈ I.image Prod.fst, p l ≤ 1 := hm.scale _
  linarith only [hs,ha,hb]

theorem passiveGap_bound (h : Ready a R α V S W k)
    (hm : Loss.Moments a R α 2 S) (hα : α ≤ R) (hw : 0 ≤ w)
    (hL : ∀ j, 1 ≤ L j ∧ L j ≤ Damping.Waits.freq R a j.val.1)
    (hz : ∀ j ∈ Aᶜ, ‖z j‖ ≤ cutoff α S j.val.1)
    (hy : ∀ j ∈ Aᶜ, ‖y j‖ ≤ cutoff α S j.val.1)
    (hd : ∀ j ∈ Aᶜ, ‖z j - y j‖ ≤ Real.sqrt (cutoff α S j.val.1) * w)
    (hf : ∑ j, Damping.Waits.freq R a j.val.1 * ‖f j - g j‖ ≤ w) :
    passiveGap A L (fun j => tolerance (Damping.Waits.freq R a j.val.1)) z y f g ≤ 2 * w := by
  classical
  have hsum : passiveGap A L (fun j => tolerance (Damping.Waits.freq R a j.val.1)) z y f g =
      (∑ j ∈ Aᶜ, L j * (‖z j‖ + ‖y j‖ + tolerance (Damping.Waits.freq R a j.val.1)) *
        ‖z j-y j‖) + ∑ j, ‖f j-g j‖ := by
    unfold passiveGap
    refine congrArg (· + ∑ j, ‖f j-g j‖) (sum_congr ?_ (fun _ _ => rfl))
    ext j
    simp
  rw [hsum,two_mul]
  refine add_le_add ?_ ((sum_le_sum ?_).trans hf)
  · let p (j : I) := Damping.Waits.freq R a j.val.1 * cutoff α S j.val.1
    have hp (j : I) : 0 ≤ p j :=
      mul_nonneg (freq_pos h.rpos h.apos _).le (cutoff_pos ..).le
    have hm' : 3 * ∑ j ∈ Aᶜ, p j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ)
        (fun j _ _ => hp j)) (by norm_num : (0:ℝ) ≤ 3)).trans
        (passive_moment_bound h.toSchedule hm I)
    refine le_trans (b := ∑ j ∈ Aᶜ, 3 * p j * w) (sum_le_sum ?_) ?_
    · intro j hj
      have he : cutoff α S j.val.1 ≤ 1 := by simpa using hm.speed {j.val.1}
      have hs := Real.sqrt_le_one.mpr he
      have hu := (hd _ hj).trans (mul_le_of_le_one_left hw hs)
      have hv := add_le_add (add_le_add (hz _ hj) (hy _ hj)) (tolerance_le_cutoff h hα j.val)
      have hl := zero_le_one.trans (hL j).1
      have ht := tolerance_pos (Damping.Waits.freq R a j.val.1)
      refine mul_le_mul ?_ hu (norm_nonneg _) (mul_nonneg (by norm_num) (hp _))
      exact (mul_le_mul (hL j).2 hv (by positivity) (hl.trans (hL j).2)).trans_eq
        (by unfold p;ring)
    rw [← sum_mul,← mul_sum]
    exact mul_le_of_le_one_left hw hm'
  intro j _
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_freq h.scale h.growth.le _)

end Kirchhoff.Weights.Cluster

