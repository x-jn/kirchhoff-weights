module

public import Unified.StageMultiplier

@[expose] public section

/-!
# Propagation from the last old middle

Only subproducts on the output side enter this estimate. The model
can be propagated by a different sequence, such as the sequence of
frozen-period transfers in Step 1 of the extension.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Weights.Phase Real Finset

variable {T U : ℕ → Op} {d w : ℕ → ℝ} {x y : ℕ → Plane} {m s n : ℕ}
  {B E C P D a f ε q w₀ w₁ : ℝ}

/-- Discrete variation of constants with a bound on every forward
subproduct. The norm of the error of one step is denoted by w i. -/
theorem transport (hm : m ≤ s) (hT : ProductBound T m s B)
    (hx : ∀ i ∈ Ico m s, x (i+1) = T i (x i))
    (hy : ∀ i ∈ Ico m s, y (i+1) = U i (y i))
    (hw : ∀ i ∈ Ico m s, ‖T i - U i‖ * ‖y i‖ ≤ w i) :
    ‖x s - y s‖ ≤ B * (‖x m - y m‖ + ∑ i ∈ Ico m s, w i) := by
  have ht (i : ℕ) (hi : m ≤ i) (his : i ≤ s) (z : Plane) :
      ‖travel T i s z‖ ≤ B*‖z‖ :=
    ((travel T i s).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((hT.interval hi le_rfl).travel_le his) (norm_nonneg _))
  have hn : 0 ≤ B := (norm_nonneg _).trans (hT.travel_le hm)
  have hu (i : ℕ) (hi : m ≤ i) (his : i ≤ s) :
      ‖travel T i s (x i - y i)‖ ≤ B * (‖x m - y m‖ + ∑ k ∈ Ico m i, w k) := by
    induction i,hi using Nat.le_induction with
    | base => simpa using ht m le_rfl hm (x m-y m)
    | succ i hi ih =>
      have he : i ∈ Ico m s := mem_Ico.mpr ⟨hi,his⟩
      have hdiff : x (i+1)-y (i+1) = T i (x i-y i) + (T i-U i) (y i) := by
        rw [hx i he,hy i he,map_sub]
        change _ = _ + (T i (y i)-U i (y i))
        exact (sub_add_sub_cancel _ _ _).symm
      have hpre := ih (Nat.le_of_succ_le his)
      rw [travel_split T (Nat.le_succ i) his,travel_one,
        ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply] at hpre
      rw [hdiff,map_add,sum_Ico_succ_top hi,← add_assoc,mul_add B (_+_)]
      refine (norm_add_le ..).trans (add_le_add hpre ?_)
      exact (ht (i+1) (Nat.le_succ_of_le hi) his _).trans
        (mul_le_mul_of_nonneg_left (((T i-U i).le_opNorm _).trans (hw i he)) hn)
  have h := hu s hm le_rfl
  rw [travel_self] at h
  exact h

theorem append_cost (hε : 0 < ε) (he : ε ≤ 1) (hf : 1 ≤ f)
    (hq : 0 ≤ q) (h₀ : w₀ ≤ 2*q) (h₁ : q ≤ a*w₁) (hw : 0 ≤ w₁)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hsmall : a * (2+C*P*D) * (f*ε) ≤ 1) :
    (√ε)⁻¹ * (ε^2*w₀ + (C*f*q * (P*ε^3))*D) ≤ √ε*w₁ := by
  have hf0 := zero_le_one.trans hf
  have hε' := sqrt_pos.mpr hε
  rw [inv_mul_le_iff₀ hε',← mul_assoc (√ε),mul_self_sqrt hε.le]
  calc
    _ ≤ (2+C*P*D)*f*ε^2*q := by
      have h2 := le_mul_of_one_le_right (show 0 ≤ 2*ε^2*q by positivity) hf
      have h3 := mul_le_of_le_one_right (show 0 ≤ C*f*q*P*ε^2*D by positivity) he
      linarith only [h2,h3,mul_le_mul_of_nonneg_left h₀ (sq_nonneg ε)]
    _ ≤ (2+C*P*D)*f*ε^2*(a*w₁) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hε.le hw)]

/-- The model needs no transfer cost estimate, only a size estimate.
The cost on the true path is charged after removing the physical
damping, which is contractive on every future segment. -/
theorem append (hm : m ≤ s) (hT : ProductBound T m s (√ε)⁻¹)
    (hd : ∀ i ∈ Ico m s, 0 ≤ d i)
    (hx : ∀ i ∈ Ico m s, x (i+1) = physical T d i (x i))
    (hy : ∀ i ∈ Ico m s, y (i+1) = U i (y i))
    (hinit : ‖x m-y m‖ ≤ ε^2*w₀)
    (hmodel : ∀ i ∈ Ico m s, ‖y i‖ ≤ P*ε^3)
    (hdiff : ∀ i ∈ Ico m s, ‖physical T d i-U i‖ ≤ C*f*q*w i)
    (hwsum : ∑ i ∈ Ico m s, w i ≤ D)
    (hε : 0 < ε) (he : ε ≤ 1) (hf : 1 ≤ f)
    (hq : 0 ≤ q) (h₀ : w₀ ≤ 2*q) (h₁ : q ≤ a*w₁) (hw : 0 ≤ w₁)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hsmall : a * (2+C*P*D) * (f*ε) ≤ 1) :
    ‖x s-y s‖ ≤ √ε*w₁ := by
  refine le_trans ?_ (append_cost hε he hf hq h₀ h₁ hw hC hP hD hsmall)
  have hf0 := zero_le_one.trans hf
  have hstep (i) (hi : i ∈ Ico m s) :
      ‖physical T d i-U i‖ * ‖y i‖ ≤ C*f*q*(P*ε^3) * w i :=
    (mul_le_mul (hdiff i hi) (hmodel i hi) (norm_nonneg _)
      ((norm_nonneg _).trans (hdiff i hi))).trans_eq (by ring)
  refine (transport hm (product_physical hT hd) hx hy hstep).trans
    (mul_le_mul_of_nonneg_left (add_le_add hinit ?_) (by positivity))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hwsum (by positivity)

end Kirchhoff.Unified.Stage.Passive
