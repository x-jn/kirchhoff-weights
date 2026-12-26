module

public import Weights.PhaseLines
public import Weights.PhaseTransfer

@[expose] public section

/-!
# Signed hyperbolic divisors and the two directions of travel

The model is compared with the signed normalized chronological
product. Norms, defects and the lower bound for the pull use the
absolute values of the same divisors.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Cascade.Products Finset
open scoped InnerProduct

variable {T : ℕ → Op} {g : ℕ → ℝ} {e : Plane} {P : Op}
    {B c ε : ℝ} {a b s t N : ℕ}

def shift {X : Type*} (u : ℕ → X) (s j : ℕ) := u (s+j)

def mirror {X : Type*} (u : ℕ → X) (t j : ℕ) := u (t-(j+1))

def reverseOp (T : ℕ → Op) (t j : ℕ) := adjugate (mirror T t j)

def magnitude (g : ℕ → ℝ) (j : ℕ) := |g j|

theorem segment_shift (T : ℕ → Op) (s a b : ℕ) :
    segment (shift T s) a b = segment T (s+a) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [segment_succ,segment_succ,ih,shift,Nat.add_assoc]

theorem segment_reverse (T : ℕ → Op) (ht : a+b ≤ t) :
    segment (reverseOp T t) a b = adjugate (segment T (t-(a+b)) b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [segment_succ, ih (by omega), segment_succ_left, adjugate_prod, reverseOp, mirror,
      show t-(a+(b+1))+1 = t-(a+b) by omega, Nat.add_assoc]

theorem scaled_shift (T : ℕ → Op) (g : ℕ → ℝ) (s : ℕ) :
    scaled (shift T s) (shift g s) = shift (scaled T g) s := rfl

theorem scaled_reverse (T : ℕ → Op) (g : ℕ → ℝ) (t : ℕ) :
    scaled (reverseOp T t) (mirror g t) = reverseOp (scaled T g) t := by
  funext j
  simp only [scaled,reverseOp,mirror,adjugate_smul]

@[simp] theorem divisor_abs (g : ℕ → ℝ) (a b : ℕ) :
    divisor (magnitude g) a b = |divisor g a b| := by
  induction b with
  | zero => simp
  | succ b ih => rw [divisor_succ,divisor_succ,ih,abs_mul,magnitude]

theorem segment_scaled_abs (T : ℕ → Op) (g : ℕ → ℝ) (a b : ℕ) :
    ‖segment (scaled T (magnitude g)) a b‖ = ‖segment (scaled T g) a b‖ := by
  rw [segment_scaled,segment_scaled,norm_smul,norm_smul,divisor_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_inv,abs_inv,abs_abs]

theorem defect_scaled_abs (T : ℕ → Op) (g : ℕ → ℝ) (N : ℕ) (e : Plane) :
    ‖defect (segment (scaled T (magnitude g)) 0 N) e‖ =
      ‖defect (segment (scaled T g) 0 N) e‖ := by
  rw [segment_scaled,segment_scaled,defect_smul,defect_smul,norm_smul,norm_smul,
    divisor_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_inv,abs_inv,abs_abs]

theorem ProductBound.past (h : ProductBound (scaled T g) s t B) (hst : s ≤ t) :
    ScaledBound (shift T s) (magnitude (shift g s)) (t-s) B := by
  intro i j hij
  rw [segment_scaled_abs,scaled_shift,segment_shift]
  exact h _ _ (by omega) (by omega)

theorem ProductBound.future (h : ProductBound (scaled T g) s t B) (hst : s ≤ t) :
    ScaledBound (reverseOp T t) (magnitude (mirror g t)) (t-s) B := by
  intro i j hij
  rw [segment_scaled_abs,scaled_reverse,segment_reverse _ (by omega),norm_adjugate]
  exact h _ _ (by omega) (by omega)

/-- The normalized inequalities suffice for both the physical pull
and the direction error, independently of all eigenvalue signs. -/
theorem pull_axis_of_signed (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ magnitude g j)
    (hc : 0 < c) (hP : c + ε ≤ ‖segment (scaled T g) 0 N‖)
    (hd : ‖defect (segment (scaled T g) 0 N) e‖ ≤ ε) :
    Pull T (magnitude g) N e c ∧ ‖prepared T N e N - e‖ ≤ ε / c := by
  rw [← segment_scaled_abs] at hP
  rw [← defect_scaled_abs] at hd
  have hD := divisor_pos hg 0 N
  have h := norm_le_pull_add_defect (segment (scaled T (magnitude g)) 0 N) he
  have hl : c ≤ ‖((segment (scaled T (magnitude g)) 0 N)†) e‖ := by linarith
  rw [segment_scaled, map_smulₛₗ, conj_trivial] at hl
  change c ≤ ‖(divisor (magnitude g) 0 N)⁻¹ • ((segment T 0 N)†) e‖ at hl
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hD).le,← div_eq_inv_mul,
    le_div_iff₀ hD] at hl
  have hpos := (mul_pos hc hD).trans_le hl
  rw [segment_scaled,defect_smul,norm_normalize hD,div_le_iff₀ hD] at hd
  refine ⟨hl,(axis_error (norm_pos_iff.mp hpos)).trans ?_⟩
  refine (div_le_div₀ ((norm_nonneg _).trans hd) hd (mul_pos hc hD) hl).trans_eq ?_
  field_simp

theorem pull_axis_of_model (he : ‖e‖ = 1) (hg : ∀ j, 1 ≤ magnitude g j)
    (hc : 0 < c) (hn : c + 2*ε ≤ ‖P‖) (hd : defect P e = 0)
    (herr : ‖segment (scaled T g) 0 N - P‖ ≤ ε) :
    Pull T (magnitude g) N e c ∧ ‖prepared T N e N - e‖ ≤ ε / c := by
  refine pull_axis_of_signed he hg hc ?_ ?_
  · have hu := norm_sub_norm_le P (segment (scaled T g) 0 N)
    rw [norm_sub_rev] at hu
    linarith
  · have hu := norm_defect (segment (scaled T g) 0 N - P) he
    rw [defect_sub,hd,sub_zero] at hu
    exact hu.trans herr

theorem pull_axis_empty (T : ℕ → Op) (g : ℕ → ℝ) (he : ‖e‖ = 1) (hc : c ≤ 1) :
    Pull T g 0 e c ∧ prepared T 0 e 0 = e := by
  refine ⟨?_,prepared_empty T he⟩
  rw [Pull,divisor_zero,segment_zero,ContinuousLinearMap.adjoint_one,mul_one]
  exact hc.trans he.ge

end Kirchhoff.Weights.Phase
