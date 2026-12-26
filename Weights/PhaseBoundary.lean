module

public import Weights.PhaseZeta

@[expose] public section

/-!
# Varying future truncations and the scalar boundary correction

After a removal the two truncations can have different endpoints.
Their common outgoing return block is counted from its marked end.
The geometric sum involves only the local growth of the error weight.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Cascade.Products Finset
open scoped RealInnerProductSpace InnerProduct

variable {T U : ℕ → Op} {g h : ℕ → ℝ} {e : Plane} {s t u n : ℕ}
    {B c μ α A d : ℝ}

/-- Exact norm bound for testing the old value against the new unit normal. -/
theorem boundary_change {P Q : Op} {x : Plane} (he : ‖e‖ = 1)
    (hP : P.det = 1) (hQ : Q.det = 1) (hx : x ∈ line P e) :
    |perp Q e x| ≤ ‖axis Q e - axis P e‖ * ‖x‖ := by
  have h₁ := mem_line_iff (pull_ne_zero hP he) |>.mp hx
  have h₂ := (perp Q e).le_opNorm (axis Q e - axis P e)
  rw [map_sub,perp_axis,zero_sub,norm_neg,norm_perp (pull_ne_zero hQ he),one_mul,
    Real.norm_eq_abs] at h₂
  have h₃ := abs_real_inner_le_norm e x
  rw [he,one_mul] at h₃
  calc
    _ = |perp Q e (⟪e,x⟫ • axis P e)| := congrArg (fun y => |perp Q e y|) h₁
    _ = |perp Q e (axis P e)| * |⟪e,x⟫| := by rw [map_smul,smul_eq_mul,abs_mul,mul_comm]
    _ ≤ _ := mul_le_mul h₂ h₃ (abs_nonneg _) (norm_nonneg _)

def returnCost (μ α : ℝ) := 1 / (1 - Real.exp (α - 4*μ))

theorem returnCost_pos (hα : α < 4*μ) : 0 < returnCost μ α :=
  one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem return_sum (hμ : 0 ≤ μ) (hα : α < 4*μ) (n : ℕ) :
    ∑ r ∈ range n, Real.exp (-4*μ*(r+1)) * Real.exp (α*r) ≤ returnCost μ α := by
  have hu : ∑ r ∈ range n, Real.exp (α-4*μ)^r ≤ returnCost μ α := by
    rw [returnCost,le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))]
    linarith [geom_sum_mul (Real.exp (α-4*μ)) n,
      pow_nonneg (Real.exp_pos (α-4*μ)).le n]
  refine (sum_le_sum ?_).trans hu
  intro j _
  rw [← Real.exp_add, ← Real.exp_mul_natCast, Real.exp_le_exp]
  linarith

theorem return_errors {v : ℕ → ℝ} (hμ : 0 ≤ μ) (hα : α < 4*μ)
    (hA : 0 ≤ A) (hd : 0 ≤ d)
    (h : ∀ j < n, v j ≤ A * (Real.exp (α*j) * d)) :
    ∑ j ∈ range n, Real.exp (-4*μ*(j+1)) * v j ≤ returnCost μ α * A * d := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (return_sum hμ hα n) (mul_nonneg hA hd))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro j hj
  exact (mul_le_mul_of_nonneg_left (h _ (mem_range.mp hj)) (Real.exp_pos _).le).trans_eq
    (by ring)

def boundaryCost (B c μ α A : ℝ) := (B/c)^2 * Real.exp (2*μ) * (1 + returnCost μ α * A)

/-- A weighted boundary estimate with arbitrary previous histories.
In the future orientation the first error is the transfer at s itself,
and the next one is the transfer at s+1. -/
theorem recent_future (he : ‖e‖ = 1) (hμ : 0 ≤ μ) (hα : α < 4*μ)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound (reverseOp T t) g (t-s) B)
    (hb' : ScaledBound (reverseOp U u) h (u-s) B)
    (hp : Pull (reverseOp T t) g (t-s) e c) (hq : Pull (reverseOp U u) h (u-s) e c)
    (hd : ∀ j, (T j).det = 1) (hd' : ∀ j, (U j).det = 1)
    (ht : s+n ≤ t) (hu : s+n ≤ u)
    (hs : ∀ j, t-s-n ≤ j → j < t-s → Real.exp (2*μ) ≤ g j)
    (hs' : ∀ j, u-s-n ≤ j → j < u-s → Real.exp (2*μ) ≤ h j)
    (hA : 0 ≤ A) (hf : Real.exp (-4*μ*n) ≤ d)
    (herr : ∀ j < n, ‖T (s+j) - U (s+j)‖ ≤ A * (Real.exp (α*j) * d)) :
    ‖futureValue T s t e s - futureValue U s u e s‖ ≤ boundaryCost B c μ α A * d := by
  rw [future_inside (by omega : s ≤ t),future_inside (by omega : s ≤ u)]
  have hx := prepared_suffix he hμ hg hh hB hc hb hb' hp hq
    (fun _ => (det_adjugate _).trans (hd _)) (fun _ => (det_adjugate _).trans (hd' _))
    (by omega : n ≤ t-s) (by omega : n ≤ u-s) hs hs'
  rw [boundaryCost,mul_assoc _ (1 + _),add_mul,one_mul]
  refine hx.trans (mul_le_mul_of_nonneg_left (add_le_add hf ?_) (by positivity))
  refine return_errors hμ hα hA ((Real.exp_pos _).le.trans hf) ?_
  intro j hj
  rw [reverseOp,reverseOp,norm_adjugate_sub,mirror,mirror,
    show u-(u-s-(j+1)+1) = s+j by omega,show t-(t-s-(j+1)+1) = s+j by omega,
    norm_sub_rev]
  exact herr _ hj

end Kirchhoff.Weights.Phase
