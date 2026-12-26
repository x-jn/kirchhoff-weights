module

public import Weights.PhaseDamped

@[expose] public section

/-!
# Old packet steps with an unchanged damping shear

The two periods can have different durations and different stiffness
curves. Comparing the sheared equations directly is essential here.
There is no additive shear error on a previously selected flight.
-/

noncomputable section
namespace Damping.Clusters.Transfer
open Set Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Weights Kirchhoff.Weights.Phase
open Damping.Transfer (reduced shift shear shear_control)

variable {p q : Old.Period} {δ F L k ρ : ℝ}

def commonCost (L F : ℝ) := 8 * (2*L+1)*F * Real.exp (arcBound L F)^2

theorem commonCost_nonneg (hL : 0 ≤ L) (hF : 0 ≤ F) : 0 ≤ commonCost L F := by
  unfold commonCost
  positivity

theorem common_difference (hL : 1 ≤ L) (hF : 0 ≤ F)
    (hp : Old.Period.Valid L p) (hq : Old.Period.Valid L q) (hx : Old.Period.Close p q δ)
    (hρ : |ρ| ≤ F) (hk : |k| ≤ 1) :
    ‖ofPairOp (reduced k p ρ) - ofPairOp (reduced k q ρ)‖ ≤ commonCost L F * δ := by
  have hl := zero_le_one.trans hL
  have hd := hx.nonneg
  have hbound : 1 ≤ arcBound L F := le_add_of_nonneg_right (by positivity)
  obtain ⟨h₁,h₂⟩ := field_size hL hF hp hρ hk
  obtain ⟨h₃,h₄⟩ := field_size hL hF hq hρ hk
  have hs : |p.speed ρ - q.speed ρ| ≤ δ*F := by
    rw [Old.Period.speed,Old.Period.speed,← sub_mul,abs_mul]
    exact mul_le_mul hx.1 hρ (abs_nonneg _) hd
  have ht : |q.speed ρ| ≤ L*F := by
    rw [Old.Period.speed,abs_mul,abs_of_pos (hq.1.pos hL)]
    exact mul_le_mul hq.1.2 hρ (abs_nonneg _) hl
  have h₅ : |p.speed ρ - q.speed ρ| ≤ (2*L+1)*F*δ := by
    refine hs.trans ?_
    linarith only [mul_nonneg (mul_nonneg hl hF) hd]
  have h₆ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |p.speed ρ * (p.curve u-k^2) - q.speed ρ * (q.curve u-k^2)| ≤ (2*L+1)*F*δ := by
    refine (abs_sub_le _ (q.speed ρ * (p.curve u-k^2)) _).trans ?_
    rw [← sub_mul,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_mul]
    have hu' : |p.curve u-k^2| ≤ L+1 := by
      refine (abs_sub ..).trans (add_le_add (hp.2.abs hL hu) ?_)
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hk
    exact (add_le_add (mul_le_mul hs hu' (abs_nonneg _) (by positivity))
      (mul_le_mul ht (hx.2 _ hu) (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hc : Continuous (shift k p).curve := hp.2.1.sub continuous_const
  have hc' : Continuous (shift k q).curve := hq.2.1.sub continuous_const
  have hdif : ‖(shift k p).U ρ - (shift k q).U ρ‖ ≤
      (2*L+1)*F*δ * Real.exp (arcBound L F)^2 :=
    PassiveTransfer.perturbation hc hc' hbound (by positivity) h₁ h₃ h₂ h₄ h₅ h₆
  have hneg := (shear_control (by rwa [abs_neg] : |-k| ≤ 1)).norm
  have hpos := (shear_control hk).norm
  rw [← map_sub,reduced,reduced,← sub_mul,← mul_sub]
  refine (ofPairOp_bound _).trans ?_
  have hi := (norm_mul_le (shear (-k)) ((shift k p).U ρ - (shift k q).U ρ)).trans
    (mul_le_mul hneg hdif (norm_nonneg _) (by norm_num))
  have hj := (norm_mul_le _ (shear k)).trans (mul_le_mul hi hpos (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold commonCost; ring)

end Damping.Clusters.Transfer
