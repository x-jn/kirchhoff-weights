module

public import Unified.StagePhysical
public import Weights.PhaseStable

@[expose] public section

/-!
# Scalar damping and normalized solutions in chronological coordinates

For the past the scalar is the exponential of the accumulated damping,
and for the future it is its reciprocal. Both directions are proved by
uniqueness from the normalized vector at the inner endpoint.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Cascade.Products Weights.Phase Finset Real

variable {T U : ℕ → Op} {d d' : ℕ → ℝ} {b j l s t : ℕ} {A B L : ℝ}

theorem damped_step {z : ℕ → Plane} (d : ℕ → ℝ) (b : ℕ)
    (hz : z (j+1) = T j (z j)) :
    multiplier d b (j+1) • z (j+1) = physical T d j (multiplier d b j • z j) := by
  rw [multiplier_succ, hz, physical_apply, map_smul, mul_smul]

theorem zeta_past (hT : ∀ j, (T j).det = 1) (d : ℕ → ℝ) (v : Plane)
    (hl : l ≤ b) (hj : j ≤ b) :
    zeta T d b (travel T l b) v j = multiplier d b j • pastValue T l b v j := by
  apply (propagate_iff hT (d := d) (z := zeta T d b (travel T l b) v)
    (z' := fun i => multiplier d b i • pastValue T l b v i) hj
    (fun _ _ _ => zeta_succ hT ..)
    (fun i _ _ => damped_step (z := pastValue T l b v) d b (past_step (hT i) l b v))).mpr
  rw [zeta_endpoint,multiplier_self,one_smul,past_inside hl,prepared_end,
    segment_shift,Nat.add_zero,travel]

theorem zeta_future (hT : ∀ j, (T j).det = 1) (d : ℕ → ℝ) (v : Plane)
    (hl : b ≤ l) (hj : b ≤ j) :
    zeta T d b (adjugate (travel T b l)) v j =
      multiplier d b j • futureValue T b l v j := by
  apply (propagate_iff hT (d := d) (z := zeta T d b (adjugate (travel T b l)) v)
    (z' := fun i => multiplier d b i • futureValue T b l v i) hj
    (fun _ _ _ => zeta_succ hT ..)
    (fun i _ _ => damped_step (z := futureValue T b l v) d b (future_step (hT i) b l v))).mp
  rw [zeta_endpoint,multiplier_self,one_smul,future_inside hl,prepared_end,
    segment_reverse T (by omega : 0+(l-b) ≤ l),show l-(0+(l-b)) = b by omega,travel]

theorem multiplier_pos (d : ℕ → ℝ) (s t : ℕ) : 0 < multiplier d s t := exp_pos _

theorem multiplier_le_one (hst : s ≤ t) (hd : ∀ i ∈ Ico s t, 0 ≤ d i) :
    multiplier d s t ≤ 1 := by
  rw [future_multiplier d hst,exp_le_one_iff]
  exact neg_nonpos.mpr (sum_nonneg hd)

theorem travel_physical (T : ℕ → Op) (d : ℕ → ℝ) (hst : s ≤ t) :
    travel (physical T d) s t = multiplier d s t • travel T s t := by
  induction t,hst using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    rw [travel_split _ h (Nat.le_succ _), travel_split T h (Nat.le_succ _),
      travel_one, travel_one, ih, multiplier_succ]
    apply ContinuousLinearMap.ext
    intro x
    change exp (-d t) • T t (multiplier d s t • travel T s t x) =
      (exp (-d t) * multiplier d s t) • T t (travel T s t x)
    rw [map_smul,mul_smul]

theorem product_physical (hT : ProductBound T s t B) (hd : ∀ i ∈ Ico s t, 0 ≤ d i) :
    ProductBound (physical T d) s t B := by
  intro i n hi hn
  have he := travel_physical T d (Nat.le_add_right i n)
  rw [travel,travel,Nat.add_sub_cancel_left] at he
  rw [he,norm_smul, Real.norm_of_nonneg (multiplier_pos ..).le]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (multiplier_le_one (Nat.le_add_right _ _) (fun k hk => hd k
      (mem_Ico.mpr ⟨hi.trans (mem_Ico.mp hk).1,(mem_Ico.mp hk).2.trans_le hn⟩)))).trans
    (hT i n hi hn)

private theorem exp_diff_le {x y : ℝ} (hx : exp x ≤ A) : exp x - exp y ≤ A * |x-y| := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x)=y by ring] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
  linarith only [he]

theorem exp_sub_le {x y : ℝ} (hx : exp x ≤ A) (hy : exp y ≤ A) :
    |exp x - exp y| ≤ A * |x-y| := by
  have he := exp_diff_le (y := x) hy
  rw [abs_sub_comm y] at he
  exact abs_le.mpr ⟨by linarith only [he],exp_diff_le hx⟩

theorem multiplier_sub_le (h : multiplier d b j ≤ A) (h' : multiplier d' b j ≤ A) :
    |multiplier d b j - multiplier d' b j| ≤
      A * ∑ i ∈ Ico (min b j) (max b j), |d i - d' i| := by
  have ha := (multiplier_pos ..).le.trans h
  rcases le_total b j with hj|hj
  · rw [min_eq_left hj, max_eq_right hj, future_multiplier d hj,
      future_multiplier d' hj]
    rw [future_multiplier d hj] at h
    rw [future_multiplier d' hj] at h'
    refine (exp_sub_le h h').trans (mul_le_mul_of_nonneg_left ?_ ha)
    rw [neg_sub_neg, abs_sub_comm, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  · rw [min_eq_right hj, max_eq_left hj, past_multiplier d hj, past_multiplier d' hj]
    rw [past_multiplier d hj] at h
    rw [past_multiplier d' hj] at h'
    refine (exp_sub_le h h').trans (mul_le_mul_of_nonneg_left ?_ ha)
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _

theorem damped_difference (x y : Plane) (h : multiplier d b j ≤ A) (h' : multiplier d' b j ≤ A) :
    ‖multiplier d b j • x - multiplier d' b j • y‖ ≤
      A * ‖x-y‖ + (A * ‖y‖) * ∑ i ∈ Ico (min b j) (max b j), |d i - d' i| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (multiplier d b j • y) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (multiplier_pos ..), Real.norm_eq_abs, mul_right_comm A ‖y‖]
  exact add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (multiplier_sub_le h h') (norm_nonneg _))

theorem physical_future_bound {v : Plane}
    (hT : ∀ j, (T j).det = 1) (hl : b ≤ l) (hj : b ≤ j)
    (hd : ∀ i ∈ Ico b j, 0 ≤ d i) (h : ‖futureValue T b l v j‖ ≤ L) :
    ‖zeta T d b (adjugate (travel T b l)) v j‖ ≤ L := by
  rw [zeta_future hT d v hl hj,norm_smul,Real.norm_of_nonneg (multiplier_pos ..).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (multiplier_le_one hj hd)).trans h

end Kirchhoff.Unified.Stage.Passive
