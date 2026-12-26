module

public import Weights.ClusterSection
public import Weights.ClusterOffsetBudget

@[expose] public section

/-!
# Spectral corrections of both quadratic coordinates

The low velocity has been removed before taking moments.  Keeping the
spectral correction fixed eliminates the quadratic term in its variation.
The resulting estimate is proportional to the change of the active
inputs, including at coincident inputs.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]

def adjustment (A : Finset ι) (s : ι → ℝ) (f : ∀ j, C(Ω j, ℝ)) :=
  (∑ j, moment (ν j) (s j) (f j)) - ∑ j ∈ A, s j^2

variable {A : Finset ι} {s t κ : ι → ℝ} {f : ∀ j, C(Ω j, ℝ)} {D H : ℝ}

theorem adjustment_eq (A : Finset ι) (s : ι → ℝ) (f : ∀ j, C(Ω j, ℝ)) :
    adjustment ν A s f =
      (∑ j, (moment (ν j) (s j) (f j) - s j^2)) + ∑ j ∈ Aᶜ, s j^2 := by
  rw [adjustment,sum_sub_distrib,← sum_add_sum_compl A (fun j => s j^2)]
  ring

theorem adjustment_bound (hs : ∀ j, |s j| ≤ H) (hf : ∀ j, ‖f j‖ ≤ κ j)
    (hk : ∀ j, κ j ≤ 1) :
    |adjustment ν A s f| ≤ (2*H+1) * (∑ j, κ j) + ∑ j ∈ Aᶜ, s j^2 := by
  rw [adjustment_eq,mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs ..).trans ?_) ?_)
  · apply sum_le_sum
    intro j _
    have hv := moment_correction (ν j) (s j) (s j) (f j) 0
    simp only [show moment (ν j) (s j) 0 = s j ^ 2 by simp [moment],
      sub_self,sub_zero,abs_zero,norm_zero,mul_zero,zero_add,add_zero] at hv
    refine hv.trans (mul_le_mul ?_ (hf j) (norm_nonneg _) ?_)
    · exact add_le_add (mul_le_mul_of_nonneg_left (hs j) zero_le_two) ((hf j).trans (hk j))
    have := (abs_nonneg _).trans (hs j)
    positivity
  exact (abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)).le


theorem adjustment_variation (h : ∀ j, |s j - t j| ≤ D)
    (hf : ∀ j, ‖f j‖ ≤ κ j) (hp : ∀ j ∉ A, s j = t j) :
    |adjustment ν A s f - adjustment ν A t f| ≤ 2 * (∑ j, κ j) * D := by
  have he : ∑ j ∈ Aᶜ, s j^2 = ∑ j ∈ Aᶜ, t j^2 := by
    refine sum_congr rfl fun j hj => ?_
    rw [hp j (mem_compl.mp hj)]
  rw [adjustment_eq,adjustment_eq,he,add_sub_add_right_eq_sub,← sum_sub_distrib,
    mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  have hv := moment_correction (ν j) (s j) (t j) (f j) (f j)
  simp only [sub_self,norm_zero,mul_zero,add_zero] at hv
  exact hv.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hf j) zero_le_two)
    (h j) (abs_nonneg _) (mul_nonneg zero_le_two ((norm_nonneg _).trans (hf j))))

def positionAdjustment (A : Finset ι) (z : ι → Pair) (h : Curves Ω) :=
  adjustment ν A (fun j => (z j).1) (fun j => first (h j))

def velocityAdjustment (A : Finset ι) (low : ι) (E E' : ℝ) (z : ι → Pair) (h : Curves Ω) :=
  adjustment ν A (fun j => (z j).2) (fun j => second (h j)) - (meanV ν low h)^2 + (E-E')

def rootBudget (H E E' : ℝ) (κ : ι → ℝ) (A : Finset ι) (z : ι → Pair) :=
  (2*H+2) * (∑ j, κ j) + (∑ j ∈ Aᶜ, ‖z j‖^2) + |E-E'|

variable {low : ι} {E E' : ℝ} {z y : ι → Pair} {h : Curves Ω}

theorem adjustments (hz : ∀ j, ‖z j‖ ≤ H) (hf : ∀ j, ‖h j‖ ≤ κ j)
    (hk : ∀ j, κ j ≤ 1) (hH : 0 ≤ H)
    (A : Finset ι) (low : ι) (E E' : ℝ) :
    |positionAdjustment ν A z h| ≤ rootBudget H E E' κ A z ∧
    |velocityAdjustment ν A low E E' z h| ≤ rootBudget H E E' κ A z ∧
    |meanV ν low h| ≤ rootBudget H E E' κ A z ∧
    2 * (∑ j, κ j) ≤ rootBudget H E E' κ A z := by
  have hκ (j : ι) := (norm_nonneg _).trans (hf j)
  have hs := single_le_sum (f := κ) (fun j _ => hκ j) (mem_univ low)
  have hv := (meanV_bound ν low h).trans (hf low)
  have hm : (meanV ν low h)^2 ≤ ∑ j, κ j := by
    rw [← sq_abs,sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv.trans (hk low))).trans (hv.trans hs)
  have hu := (hκ low).trans hs
  have ht : 0 ≤ ∑ j ∈ Aᶜ, ‖z j‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : (2*H+1) * (∑ j, κ j) + ∑ j ∈ Aᶜ, ‖z j‖^2 + (meanV ν low h)^2 + |E-E'| ≤
      rootBudget H E E' κ A z := by unfold rootBudget; linarith only [hm]
  have hw : 2 * (∑ j, κ j) ≤ rootBudget H E E' κ A z := by
    unfold rootBudget
    linarith only [mul_nonneg hH hu,ht,abs_nonneg (E-E')]
  refine ⟨?_,?_,(hv.trans hs).trans ((le_mul_of_one_le_left hu (by norm_num : (1:ℝ) ≤ 2)).trans hw),hw⟩
  · refine (adjustment_bound ν (fun j => (Damping.Arcs.le_amp_fst _ _).trans (hz j))
      (fun j => (first_norm (h j)).trans (hf j)) hk).trans ?_
    refine le_trans ?_ hp
    refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
    refine add_le_add le_rfl (sum_le_sum ?_)
    intro j _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Damping.Arcs.le_amp_fst _ _) 2
  · unfold velocityAdjustment
    refine (abs_add_le _ _).trans (le_trans ?_ hp)
    refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
    rw [abs_of_nonneg (sq_nonneg (meanV ν low h))]
    refine add_le_add ((adjustment_bound ν (fun j => (Damping.Arcs.le_amp_snd _ _).trans (hz j))
      (fun j => (second_norm (h j)).trans (hf j)) hk).trans ?_) le_rfl
    refine add_le_add le_rfl (sum_le_sum ?_)
    intro j _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Damping.Arcs.le_amp_snd _ _) 2

theorem adjustment_gaps (hd : ∀ j, ‖z j - y j‖ ≤ D)
    (hf : ∀ j, ‖h j‖ ≤ κ j) (hp : ∀ j ∉ A, z j = y j)
    (low : ι) (E E' : ℝ) :
    |positionAdjustment ν A z h - positionAdjustment ν A y h| ≤ 2 * (∑ j, κ j) * D ∧
    |velocityAdjustment ν A low E E' z h - velocityAdjustment ν A low E E' y h| ≤
      2 * (∑ j, κ j) * D := by
  constructor
  · exact adjustment_variation ν (fun j => (Damping.Arcs.le_amp_fst _ _).trans (hd j))
      (fun j => (first_norm (h j)).trans (hf j)) (fun j hj => congrArg Prod.fst (hp j hj))
  rw [velocityAdjustment,velocityAdjustment,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  exact adjustment_variation ν (fun j => (Damping.Arcs.le_amp_snd _ _).trans (hd j))
    (fun j => (second_norm (h j)).trans (hf j)) (fun j hj => congrArg Prod.snd (hp j hj))

end Kirchhoff.Weights.Cluster
