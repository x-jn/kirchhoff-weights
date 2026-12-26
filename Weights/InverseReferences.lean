module

public import Weights.InverseTail
public import Weights.InverseChart

@[expose] public section

/-!
# Slotwise reference estimates for arbitrary physical parameters

Internal slots have spatial weight one. At an external slot the two
periodic marks vanish identically. Hence the stronger estimate for the
tail difference applies directly to that physical coordinate.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade.Cut Cascade.UniformInverse
open Real Filter Metric BoundedContinuousFunction
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι}
    {p q q' : Base ι} {μ M d α : ℝ} {n : ℤ}
    {f : Base ι → ℤ →ᵇ Coords r} {l u : Base ι → Coords r}
    {e : S r → Bool} {j : S r}

def SupportedEnds (l u : Base ι → Coords r) (e : S r → Bool) (p : Base ι) (d : ℝ) : Prop :=
  ∀ q ∈ closedBall p d, ∀ j, e j = true → l q j = 0 ∧ u q j = 0

omit [DecidableEq ι] in
theorem SupportedEnds.mono {d' : ℝ} (h : SupportedEnds l u e p d) (hd : d' ≤ d) :
    SupportedEnds l u e p d' :=
  fun _ hq => h _ (closedBall_subset_closedBall hd hq)

theorem SupportedEnds.external (h : SupportedEnds l u e p d)
    (hq : q ∈ closedBall p d) (hj : e j = true) (f : Base ι → ℤ →ᵇ Coords r) (n : ℤ) :
    tailAt f l u n q j = f q n j := by
  unfold tailAt markAt
  split <;> simp only [Pi.sub_apply,(h q hq j hj).1,(h q hq j hj).2,sub_zero]

namespace TailControl

variable (h : TailControl f l u p d μ M)

include h

theorem tail_size (hq : q ∈ closedBall p d) (n : ℤ) :
    ‖tailAt f l u n q‖ ≤ M * exp (-μ * Profile.distance n) := by
  unfold tailAt markAt
  split
  next hn => exact (h.size _ hq).left_profile_bound le_rfl hn
  next hn => exact (h.size _ hq).right_profile_bound le_rfl (lt_of_not_ge hn)


theorem external_size (hs : SupportedEnds l u e p d)
    (hq : q ∈ closedBall p d) (hj : e j = true) (n : ℤ) :
    ‖f q n j‖ ≤ M * exp (-μ * Profile.distance n) := by
  rw [← hs.external hq hj f n]
  exact (norm_le_pi_norm _ j).trans (h.tail_size hq n)

theorem movement (hs : SupportedEnds l u e p d) (hM : 0 ≤ M) (hα : α ≤ μ)
    (hq : q ∈ closedBall p d) (hq' : q' ∈ closedBall p d) (n : ℤ) (j : S r) :
    ‖f q n j - f q' n j‖ ≤ Profile.weight α e n j * M * ‖q-q'‖ := by
  cases hj : e j
  · have h₁ : ‖f q n j - f q' n j‖ ≤ ‖f q - f q'‖ :=
      (norm_le_pi_norm ((f q - f q') n) j).trans (norm_coe_le_norm _ _)
    rw [Profile.weight,Profile.exponent,ite_eq_right (by simp [hj] : ¬ e j = true),
      neg_zero,zero_mul,exp_zero,one_mul]
    exact h₁.trans (h.ordinary _ hq _ hq')
  · rw [← hs.external hq hj f n,← hs.external hq' hj f n,
      Profile.weight,Profile.exponent,ite_eq_left hj,mul_comm (exp _)]
    have h₁ := (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hα) (Profile.distance_nonneg n)))
    exact ((norm_le_pi_norm (tailAt f l u n q - tailAt f l u n q') j).trans
      (h.change _ _ hq _ hq')).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ hM) (norm_nonneg _))

end TailControl
end Kirchhoff.Weights.Inverse
