module

public import Weights.ClusterForecastRead
public import Weights.ClusterEnergyDelta

@[expose] public section

/-!
# Quantitative correction to the model parameters

On the added edge one may start with the weak bound on the history
error. Its coefficient in the passive squares is itself a small
passive amplitude. On an active label the absolute history estimate
already supplies the extra small factor.
-/

noncomputable section

namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster MeasureTheory Finset
open scoped Classical

variable {ι : Type*} {σ : ι → Param} {r ε : ι → ℝ}
    {b : Scale σ r} {s : State σ r} {I : Finset ι} {A : Finset I}
    {z : I → Pair} {h : Slice σ r I} {H W : ℝ}

theorem retained_bounds (he : ∀ j ∈ I, 0 ≤ ε j)
    (hs : ∀ j ∈ b.old, ‖s.z j‖ ≤ ε j) (j : I) :
    ‖retainedPoint b s j.val‖ ≤ ε j.val ∧ ‖residual b s I j‖ ≤ 2 * ε j.val := by
  have hε := he j.val j.property
  unfold residual retainedPoint retainedError
  by_cases hj : j.val ∈ b.old
  · rw [ite_eq_left hj,ite_eq_left hj]
    have hc : ‖central s.z j.val‖ ≤ ε j.val :=
      ((s.z j.val).norm_coe_le_norm _).trans (hs _ hj)
    refine ⟨hc,(ContinuousMap.norm_le _ (by positivity)).mpr ?_⟩
    intro q
    change ‖s.z j.val q - central s.z j.val‖ ≤ _
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (((s.z _).norm_coe_le_norm _).trans (hs _ hj)) hc)
  simp [hj,hε,mul_nonneg zero_le_two hε]

theorem label_charge (hA : ∀ j ∈ A, j.val ∉ b.old)
    (he : ∀ j ∈ I, ε j ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ j ∈ b.old, ‖s.z j‖ ≤ ε j)
    (hH : 0 ≤ H) (ha : ∀ j ∈ A, ‖z j‖ ≤ H ∧ ‖h j‖ ≤ ε j.val * W)
    (hp : ∀ j : I, j ∉ A → ‖z j‖ ≤ ε j.val ∧
      ‖z j - retainedPoint b s j.val‖ ≤ W)
    (hW : 0 ≤ W) (hm : ∀ j : I, ‖h j - residual b s I j‖ ≤ W) (j : I) :
    initialSize z (fill b s A z) (fun j => 2 * ε j.val) j *
      initialGap z (fill b s A z) h (residual b s I) j ≤
      (2 * H + 12) * ε j.val * W := by
  obtain ⟨hε,hε'⟩ := he j.val j.property
  by_cases hj : j ∈ A
  · obtain ⟨hz,hg⟩ := ha j hj
    simp only [initialSize,initialGap,fill,ite_eq_left hj,residual,retainedError,
      ite_eq_right (hA j hj),sub_self,norm_zero,zero_add,sub_zero]
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [hz,hε']) hg (norm_nonneg _) (by positivity)
  have he' := hm j
  obtain ⟨hz,hz'⟩ := hp j hj
  have hy := (retained_bounds (fun _ hk => (he _ hk).1) hs j).1
  simp only [initialSize,initialGap,fill,ite_eq_right hj]
  refine (mul_le_mul (show ‖z j‖ + ‖retainedPoint b s j.val‖ + 2 * (2 * ε j.val) ≤
    6 * ε j.val by linarith only [hz,hy]) (add_le_add hz' he')
    (by positivity) (by positivity)).trans ?_
  rw [← two_mul]
  calc
    _ = 12 * ε j.val * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hε) hW

theorem moment_shift (hI : b.old ⊆ I) (hA : ∀ j ∈ A, j.val ∉ b.old)
    (he : ∀ j ∈ I, ε j ∈ Set.Icc (0:ℝ) 1)
    (hh : ∀ j : I, ‖h j‖ ≤ ε j.val) (hs : ∀ j ∈ b.old, ‖s.z j‖ ≤ ε j)
    (hH : 0 ≤ H) (ha : ∀ j ∈ A, ‖z j‖ ≤ H ∧ ‖h j‖ ≤ ε j.val * W)
    (hp : ∀ j : I, j ∉ A → ‖z j‖ ≤ ε j.val ∧
      ‖z j - retainedPoint b s j.val‖ ≤ W)
    (hW : 0 ≤ W) (hm : ∀ j : I, ‖h j - residual b s I j‖ ≤ W) :
    let ν := fun j : I => b.ν j.val
    let t := (2 * H + 12) * (∑ j : I, ε j.val) * W
    |externalX ν A z h - component b Prod.fst s.z| ≤ t ∧
      |externalV ν A z h - component b Prod.snd s.z| ≤ t := by
  intro ν t
  have hg := fun j : I => (retained_bounds (fun _ hj => (he _ hj).1) hs j).2
  have hh' (j : I) : ‖h j‖ ≤ 2 * ε j.val :=
    (hh j).trans (le_mul_of_one_le_left (he _ j.property).1 one_le_two)
  have hΔ := moment_change ν z (fill b s A z) hh' hg
  have hx : activeX A (fill b s A z) = activeX A z := by
    exact sum_congr rfl fun j hj => by rw [fill,ite_eq_left hj]
  have hv : activeV A (fill b s A z) = activeV A z := by
    exact sum_congr rfl fun j hj => by rw [fill,ite_eq_left hj]
  have ht : t = ∑ j : I, (2 * H + 12) * ε j.val * W := by
    rw [← sum_mul,← mul_sum]
  obtain ⟨hu,hw⟩ := external_fill hI hA s z
  unfold externalX at hu
  unfold externalV at hw
  rw [hx] at hu
  rw [hv] at hw
  rw [← hu,← hw,externalX,externalV,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    ← strain_assemble ν z h,← kinetic_assemble ν z h,
    ← strain_assemble ν (fill b s A z) (residual b s I),
    ← kinetic_assemble ν (fill b s A z) (residual b s I),
    ← sum_position2,← sum_position2,← sum_velocity2,← sum_velocity2,
    ← sum_sub_distrib,← sum_sub_distrib,ht]
  have hd := label_charge hA he hs hH ha hp hW hm
  exact ⟨(abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => (hΔ j).1.trans (hd j)),
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => (hΔ j).2.trans (hd j))⟩

end Kirchhoff.Unified.Forecast.Packet
