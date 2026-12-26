module

public import Damping.TransferShift

@[expose] public section

/-!
# Comparing an undamped reference to a physical reduced return

Both arcs are read on the unit interval. The coefficient translation
costs at most the absolute shear. The two endpoint shears are applied
only once on this single return. All constants below are uniform for
bounded relative frequency, with no slow-frequency assumption.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions
open Old (Period)
open Damping.Transfer (shear reduced shear_apply shear_control)
open Set

variable {p q : Period} {δ F L k ρ : ℝ}

def arcBound (L F : ℝ) := 1 + L*F*(L+1)

def arcCost (L F : ℝ) := 2 * (2*L*F*Real.exp (arcBound L F)^2 + 3*Real.exp (arcBound L F))

theorem arcCost_nonneg (hL : 0 ≤ L) (hF : 0 ≤ F) : 0 ≤ arcCost L F := by
  unfold arcCost
  positivity

theorem shear_distance (k : ℝ) : ‖(1 : PairOp) - shear k‖ ≤ |k| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun z => ?_
  change ‖z - shear k z‖ ≤ _
  rw [shear_apply,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  simp only [sub_self,norm_zero,sub_add_cancel_left,norm_neg,norm_mul,Real.norm_eq_abs]
  exact max_le (by positivity) (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))

theorem shear_error (P : PairOp) (hk : |k| ≤ 1) :
    ‖P - shear (-k) * P * shear k‖ ≤ 3 * ‖P‖ * |k| := by
  have h : ‖shear (-k)‖ ≤ 2 := (shear_control (by rwa [abs_neg] : |-k| ≤ 1)).norm
  have hn : ‖(1 : PairOp) - shear (-k)‖ ≤ |k| :=
    (shear_distance _).trans_eq (abs_neg _)
  have he : P - shear (-k) * P * shear k =
      (1 - shear (-k)) * P + (shear (-k) * P) * (1 - shear k) := by
    rw [sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [he]
  have h₁ := (norm_mul_le (1-shear (-k)) P).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have h₂ := (norm_mul_le (shear (-k) * P) (1 - shear k)).trans
    (mul_le_mul ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
      (shear_distance k) (norm_nonneg _) (by positivity))
  exact (norm_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem field_size (hL : 1 ≤ L) (hF : 0 ≤ F) (hp : Period.Valid L p) (hρ : |ρ| ≤ F)
    (hk : |k| ≤ 1) :
    |p.speed ρ| ≤ arcBound L F ∧
    ∀ u ∈ Icc (0:ℝ) 1, |p.speed ρ * (p.curve u - k^2)| ≤ arcBound L F := by
  have hl := zero_le_one.trans hL
  have hs : |p.speed ρ| ≤ L*F := by
    rw [Period.speed,abs_mul,abs_of_pos (hp.1.pos hL)]
    exact mul_le_mul hp.1.2 hρ (abs_nonneg _) hl
  have hb : L*F*(L+1) ≤ arcBound L F := le_add_of_nonneg_left zero_le_one
  refine ⟨hs.trans ((le_mul_of_one_le_right (by positivity) (by linarith)).trans hb),?_⟩
  intro u hu
  rw [abs_mul]
  refine (mul_le_mul hs ?_ (abs_nonneg _) (by positivity)).trans hb
  refine (abs_sub ..).trans (add_le_add (hp.2.abs hL hu) ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hk

theorem field_difference (hL : 1 ≤ L) (hF : 0 ≤ F)
    (hp : Period.Valid L p) (hq : Period.Valid L q) (hx : Period.Close p q δ)
    (hρ : |ρ| ≤ F) (hk : |k| ≤ 1) :
    |p.speed ρ - q.speed ρ| ≤ 2*L*F*(δ+|k|) ∧
    ∀ u ∈ Icc (0:ℝ) 1,
      |p.speed ρ * p.curve u - q.speed ρ * (q.curve u - k^2)| ≤ 2*L*F*(δ+|k|) := by
  have hl := zero_le_one.trans hL
  have hd := hx.nonneg
  have hs : |p.speed ρ - q.speed ρ| ≤ δ*F := by
    rw [Period.speed,Period.speed,← sub_mul,abs_mul]
    exact mul_le_mul hx.1 hρ (abs_nonneg _) hd
  have ht : |q.speed ρ| ≤ L*F := by
    rw [Period.speed,abs_mul,abs_of_pos (hq.1.pos hL)]
    exact mul_le_mul hq.1.2 hρ (abs_nonneg _) hl
  have hk' : k^2 ≤ |k| := by
    rw [← sq_abs,pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hk
  have hv : δ*F*L + L*F*(δ+|k|) ≤ 2*L*F*(δ+|k|) := by
    linarith only [mul_nonneg (mul_nonneg hl hF) (abs_nonneg k)]
  refine ⟨hs.trans (((le_mul_of_one_le_right (by positivity) hL).trans
    (le_add_of_nonneg_right (by positivity))).trans hv),?_⟩
  intro u hu
  refine (abs_sub_le _ (q.speed ρ * p.curve u) _).trans (le_trans ?_ hv)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
  refine add_le_add (mul_le_mul hs (hp.2.abs hL hu) (abs_nonneg _) (by positivity))
    (mul_le_mul ht ?_ (abs_nonneg _) (by positivity))
  rw [show p.curve u - (q.curve u - k^2) = p.curve u - q.curve u + k^2 by ring]
  exact (abs_add_le ..).trans (add_le_add (hx.2 _ hu) ((abs_of_nonneg (sq_nonneg k)).le.trans hk'))

theorem arc_difference (hL : 1 ≤ L) (hF : 0 ≤ F)
    (hp : Period.Valid L p) (hq : Period.Valid L q) (hx : Period.Close p q δ)
    (hρ : |ρ| ≤ F) (hk : |k| ≤ 1) :
    ‖ofPairOp (p.U ρ) - ofPairOp (reduced k q ρ)‖ ≤ arcCost L F * (δ+|k|) := by
  have hl := zero_le_one.trans hL
  have hb : 1 ≤ arcBound L F := le_add_of_nonneg_right (by positivity)
  obtain ⟨h₁,h₂⟩ := field_size hL hF hp hρ (show |(0:ℝ)| ≤ 1 by simp)
  simp only [show (0:ℝ)^2 = 0 by norm_num, sub_zero] at h₂
  obtain ⟨h₃,h₄⟩ := field_size hL hF hq hρ hk
  obtain ⟨h₅,h₆⟩ := field_difference hL hF hp hq hx hρ hk
  have hd := hx.nonneg
  let q' := Damping.Transfer.shift k q
  have hq' : Continuous q'.curve := hq.2.1.sub continuous_const
  have hdif : ‖p.U ρ - q'.U ρ‖ ≤ 2*L*F*(δ+|k|) * Real.exp (arcBound L F)^2 :=
    PassiveTransfer.perturbation hp.2.1 hq' hb (by positivity) h₁ h₃ h₂ h₄ h₅ h₆
  have hn : ‖q'.U ρ‖ ≤ Real.exp (arcBound L F) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (fun z => PassiveTransfer.norm_unit_le hq' (zero_le_one.trans hb) h₃ h₄ z
        (right_mem_Icc.mpr zero_le_one))
  have hshear := (shear_error (q'.U ρ) hk).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 3))
      (le_add_of_nonneg_left hd) (abs_nonneg _) (by positivity))
  rw [← map_sub]
  refine (ofPairOp_bound _).trans ?_
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ (q'.U ρ) _).trans (add_le_add hdif hshear)
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold arcCost; ring)

end Kirchhoff.Weights.Phase
