module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Elementary slow returns and word increments

Within one copy of a periodic word there are at most ninety elementary
returns. Their sum gives the vector field for one slow Euler step, without
dividing by the number of returns. We retain the discrepancy of the
actual planar orbit from its constant periodic reference.
-/

noncomputable section

namespace Kirchhoff.Slow.Increments

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε δ M : ℝ} {B : ℕ → E → E} {N : ℕ}

/-- Run the first `j` elementary slow equations of the word. -/
def word (ε : ℝ) (B : ℕ → E → E) : ℕ → E → E
  | 0 => id
  | j + 1 => word ε B j + ε • (B j ∘ word ε B j)

@[simp] theorem word_zero (ε : ℝ) (B : ℕ → E → E) : word ε B 0 = id := rfl

theorem word_succ (ε : ℝ) (B : ℕ → E → E) (j : ℕ) (x : E) :
    word ε B (j + 1) x = word ε B j x + ε • B j (word ε B j x) := rfl

theorem word_sum (ε : ℝ) (B : ℕ → E → E) (N : ℕ) (x : E) :
    word ε B N x = x + ε • ∑ j ∈ range N, B j (word ε B j x) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [word_succ, sum_range_succ, smul_add, ← add_assoc, ← ih]

/-- Uniform bounds after applying the smooth cutoff in the slow input. -/
structure ArcBounds (B : ℕ → E → E) (N : ℕ) (M : ℝ) : Prop where
  value : ∀ j < N, ∀ x, ‖B j x‖ ≤ M
  diff : ∀ j < N, Differentiable ℝ (B j)
  deriv : ∀ j < N, ∀ x, ‖fderiv ℝ (B j) x‖ ≤ M
  deriv_lip : ∀ j < N, ∀ x y, ‖fderiv ℝ (B j) x - fderiv ℝ (B j) y‖ ≤ M * ‖x - y‖

namespace ArcBounds

theorem value_lip (h : ArcBounds B N M) {j : ℕ} (hj : j < N) (x y : E) :
    ‖B j x - B j y‖ ≤ M * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.diff j hj x) (fun x _ => h.deriv j hj x)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)

theorem differentiable (h : ArcBounds B N M) (ε : ℝ) {j : ℕ} (hj : j ≤ N) :
    Differentiable ℝ (word ε B j) := by
  induction j with
  | zero => exact differentiable_id
  | succ j ih =>
    have aux := ih (by omega)
    exact aux.add (((h.diff j hj).comp aux).const_smul ε)

theorem fderiv_succ (h : ArcBounds B N M) (ε : ℝ) {j : ℕ} (hj : j < N) (x : E) :
    fderiv ℝ (word ε B (j + 1)) x =
      fderiv ℝ (word ε B j) x +
      ε • (fderiv ℝ (B j) (word ε B j x)).comp (fderiv ℝ (word ε B j) x) := by
  have hd := h.differentiable ε hj.le x
  have hb := h.diff j hj (word ε B j x)
  rw [word, fderiv_add hd ((hb.comp x hd).const_smul ε),
      fderiv_const_smul (hb.comp x hd), fderiv_comp x hb hd]

theorem fderiv_word (h : ArcBounds B N M) (ε : ℝ) {n : ℕ} (hn : n ≤ N) (x : E) :
    fderiv ℝ (word ε B n) x = ContinuousLinearMap.id ℝ E +
      ε • ∑ j ∈ range n, (fderiv ℝ (B j) (word ε B j x)).comp (fderiv ℝ (word ε B j) x) := by
  induction n with
  | zero => simp [fderiv_id]
  | succ n ih =>
    rw [h.fderiv_succ ε hn, sum_range_succ, smul_add, ← add_assoc, ← ih (by omega)]

private theorem sum_bound {F : Type*} [NormedAddCommGroup F] {A : ℕ → F} {r : ℝ}
    (hA : ∀ j < N, ‖A j‖ ≤ r) : ‖∑ j ∈ range N, A j‖ ≤ N * r := by
  simpa using norm_sum_le_of_le (n := fun _ => r) (f := A) (range N)
    (fun j hj => hA j (mem_range.mp hj))

theorem displacement (h : ArcBounds B N M) (hε : 0 ≤ ε) {j : ℕ}
    (hj : j ≤ N) (x : E) : ‖word ε B j x - x‖ ≤ ε * (j * M) := by
  rw [word_sum, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (sum_bound fun i hi => h.value i (hi.trans_le hj) _) hε

private theorem norm_two {A : E →L[ℝ] E} {j : ℕ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hs : 180 * ε * M ≤ 1) (hj : j ≤ 90)
    (h : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 2 * j * ε * M) :
    ‖A‖ ≤ 2 := by
  have hj' : (j : ℝ) ≤ 90 := by exact_mod_cast hj
  have hsmall : 2 * j * ε * M ≤ 1 := by
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hε) hM
  exact (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ E)).trans
    ((add_le_add (h.trans hsmall) ContinuousLinearMap.norm_id_le).trans (by norm_num))

/-- The derivative has norm at most two throughout the word. -/
theorem first_variation (h : ArcBounds B N M) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hs : 180 * ε * M ≤ 1) (hN : N ≤ 90) {j : ℕ} (hj : j ≤ N) (x : E) :
    ‖fderiv ℝ (word ε B j) x - ContinuousLinearMap.id ℝ E‖ ≤ 2 * j * ε * M ∧
    ‖fderiv ℝ (word ε B j) x‖ ≤ 2 := by
  induction j with
  | zero => simp [fderiv_id, ContinuousLinearMap.norm_id_le.trans (show (1 : ℝ) ≤ 2 by norm_num)]
  | succ j ih =>
    obtain ⟨hi, hd⟩ := ih (by omega)
    suffices close : ‖fderiv ℝ (word ε B (j + 1)) x - ContinuousLinearMap.id ℝ E‖ ≤
        2 * ((j + 1 : ℕ) : ℝ) * ε * M from
      ⟨close, norm_two hε hM hs (hj.trans hN) close⟩
    rw [h.fderiv_succ ε hj, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε]
    refine (add_le_add hi (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (h.deriv j hj _) hd (norm_nonneg _) hM)) hε)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem mono (h : ArcBounds B N M) {K : ℝ} (hK : M ≤ K) : ArcBounds B N K where
  value j hj x := (h.value j hj x).trans hK
  diff := h.diff
  deriv j hj x := (h.deriv j hj x).trans hK
  deriv_lip j hj x y := (h.deriv_lip j hj x y).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

/-- Error in the value and first derivative of an individual summand when its
base point is moved back to the beginning of the word. -/
theorem summand_error (h : ArcBounds B N M) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hs : 180 * ε * M ≤ 1) (hN : N ≤ 90) {j : ℕ} (hj : j < N) (x : E) :
    ‖B j (word ε B j x) - B j x‖ ≤ 270 * ε * M ^ 2 ∧
    ‖(fderiv ℝ (B j) (word ε B j x)).comp (fderiv ℝ (word ε B j) x) -
      fderiv ℝ (B j) x‖ ≤ 270 * ε * M ^ 2 := by
  have hj' : (j : ℝ) ≤ 90 := by exact_mod_cast hj.le.trans hN
  have hbase : M * ‖word ε B j x - x‖ ≤ 90 * ε * M ^ 2 := by
    calc
      _ ≤ M * (ε * (j * M)) :=
        mul_le_mul_of_nonneg_left (h.displacement hε hj.le x) hM
      _ = (j : ℝ) * (ε * M ^ 2) := by ring
      _ ≤ 90 * (ε * M ^ 2) := mul_le_mul_of_nonneg_right hj' (by positivity)
      _ = _ := by ring
  refine ⟨(h.value_lip hj _ _).trans (hbase.trans ?_), ?_⟩
  · linarith [mul_nonneg hε (sq_nonneg M)]
  let D := fderiv ℝ (B j) (word ε B j x)
  let W := fderiv ℝ (word ε B j) x
  have hv : ‖D.comp W - D‖ ≤ 180 * ε * M ^ 2 := by
    rw [← show D.comp (W - ContinuousLinearMap.id ℝ E) = D.comp W - D by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]]
    calc
      _ ≤ M * (2 * j * ε * M) :=
        (D.opNorm_comp_le _).trans (mul_le_mul (h.deriv j hj _)
          (h.first_variation hε hM hs hN hj.le x).1 (norm_nonneg _) hM)
      _ = (j : ℝ) * (2 * ε * M ^ 2) := by ring
      _ ≤ 90 * (2 * ε * M ^ 2) := mul_le_mul_of_nonneg_right hj' (by positivity)
      _ = _ := by ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ D _).trans ?_
  exact (add_le_add hv ((h.deriv_lip j hj _ _).trans hbase)).trans (le_of_eq (by ring))

end ArcBounds

/-- A common value and derivative error constant for either word. -/
def cost (M : ℝ) := 24300 * M ^ 2 + M

theorem cost_nonneg (hM : 0 ≤ M) : 0 ≤ cost M := by unfold cost; positivity

private theorem scaled_error {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℕ → F} {v : F} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hN : N ≤ 90)
    (hsum : ‖(∑ j ∈ range N, b j) - v‖ ≤ M * (ε + δ))
    (h : ∀ j < N, ‖a j - b j‖ ≤ 270 * ε * M ^ 2) (x : F) :
    ‖x + ε • ∑ j ∈ range N, a j - (x + ε • v)‖ ≤ cost M * (ε ^ 2 + ε * δ) := by
  have hp : ‖(∑ j ∈ range N, a j) - ∑ j ∈ range N, b j‖ ≤ 90 * (270 * ε * M ^ 2) := by
    rw [← sum_sub_distrib]
    exact (ArcBounds.sum_bound (A := fun j => a j - b j) h).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity))
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hε]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp hsum)) hε).trans ?_
  unfold cost
  linarith [show 0 ≤ M ^ 2 * ε * δ by positivity]

/-- One *complete* word has slow duration `ε`. The hypotheses concern
increments at a common frozen input. Both conclusions concern the actual
composition along the moving orbit. -/
theorem word_error (h : ArcBounds B N M) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hs : 180 * ε * M ≤ 1) (hN : N ≤ 90) {V : E → E} {x : E}
    (hv : ‖(∑ j ∈ range N, B j x) - V x‖ ≤ M * (ε + δ))
    (hd : ‖(∑ j ∈ range N, fderiv ℝ (B j) x) - fderiv ℝ V x‖ ≤ M * (ε + δ)) :
    ‖word ε B N x - (x + ε • V x)‖ ≤ cost M * (ε ^ 2 + ε * δ) ∧
    ‖fderiv ℝ (word ε B N) x - (ContinuousLinearMap.id ℝ E + ε • fderiv ℝ V x)‖ ≤
      cost M * (ε ^ 2 + ε * δ) := by
  rw [word_sum, h.fderiv_word ε le_rfl]
  exact ⟨scaled_error hε hδ hN hv (fun _ hj => (h.summand_error hε hM hs hN hj x).1) _,
    scaled_error hε hδ hN hd (fun _ hj => (h.summand_error hε hM hs hN hj x).2) _⟩

section Fast

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ}
variable {Q : F → E → F} {z w : F} {η θ : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Along a fast segment, the derivative bound is evaluated only on
the closed ball containing that segment. -/
theorem fast_segment {r : ℝ} (hC : 0 ≤ C) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hd : ∀ a, ‖a‖ ≤ r → DifferentiableAt ℝ (fun b => Q b η) a)
    (hb : ∀ a, ‖a‖ ≤ r →
      ‖fderiv ℝ (fun b => Q b η) a‖ ≤ C * (‖a‖ + ε ^ 2)) :
    ‖Q z η - Q w η‖ ≤ C * (r + ε ^ 2) * ‖z - w‖ := by
  have mem : ∀ a : F, a ∈ Metric.closedBall 0 r ↔ ‖a‖ ≤ r := by
    intro a; simp [Metric.mem_closedBall]
  exact (convex_closedBall (0 : F) r).norm_image_sub_le_of_norm_fderiv_le
    (f := fun b => Q b η) (fun a ha => hd a ((mem a).mp ha))
    (fun a ha => (hb a ((mem a).mp ha)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left ((mem a).mp ha) _) hC)) ((mem w).mpr hw) ((mem z).mpr hz)

/-- The fast difference estimate entering the two-space contraction in Appendix A. -/
theorem fast_lipschitz (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ M * ε ^ 2) (hw : ‖w‖ ≤ M * ε ^ 2)
    (hd : ∀ a, ‖a‖ ≤ M * ε ^ 2 → DifferentiableAt ℝ (fun b => Q b η) a)
    (hb : ∀ a, ‖a‖ ≤ M * ε ^ 2 →
      ‖fderiv ℝ (fun b => Q b η) a‖ ≤ C * (‖a‖ + ε ^ 2))
    (hd' : Differentiable ℝ (Q w)) (hb' : ∀ x, ‖fderiv ℝ (Q w) x‖ ≤ C * ε ^ 2) :
    ‖Q z η - Q w θ‖ ≤ C * (M + 2) * ε ^ 2 * (‖z - w‖ + ‖η - θ‖) := by
  have slow : ‖Q w η - Q w θ‖ ≤ C * ε ^ 2 * ‖η - θ‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun a _ => hd' a)
      (fun a _ => hb' a) convex_univ (Set.mem_univ θ) (Set.mem_univ η)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q w η) _).trans
    ((add_le_add (fast_segment hC hz hw hd hb) slow).trans ?_)
  rw [mul_add (C * (M + 2) * ε ^ 2)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C * ε ^ 2 by positivity]) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ C * (M + 1) * ε ^ 2 by positivity])
      (norm_nonneg _))

end Fast

section Comparison

open Filter
open scoped Topology

variable {K : ℝ}

private theorem compare_sums {F : Type*} [NormedAddCommGroup F] {a b : ℕ → F}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hN : N ≤ 90) (hK : 0 ≤ K) (hM : 90 * K ≤ M)
    (h : ∀ j < N, ‖a j - b j‖ ≤ K * (ε + δ)) :
    ‖(∑ j ∈ range N, a j) - ∑ j ∈ range N, b j‖ ≤ M * (ε + δ) := by
  rw [← sum_sub_distrib]
  apply (ArcBounds.sum_bound (A := fun j => a j - b j) h).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hK).trans hM)
    (add_nonneg hε hδ)

/-- Accumulate the elementary discrepancies at the frozen input. The
limiting identity need only hold locally near that input, where a cutoff
in the second coordinate is inactive. -/
theorem frozen_estimate {A : ℕ → E → E} {V : E → E} {x : E}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hN : N ≤ 90) (hK : 0 ≤ K) (hM : 90 * K ≤ M)
    (hd : ∀ j < N, DifferentiableAt ℝ (A j) x)
    (heq : (fun y => ∑ j ∈ range N, A j y) =ᶠ[𝓝 x] V)
    (h : ∀ j < N, ‖B j x - A j x‖ ≤ K * (ε + δ) ∧
      ‖fderiv ℝ (B j) x - fderiv ℝ (A j) x‖ ≤ K * (ε + δ)) :
    ‖(∑ j ∈ range N, B j x) - V x‖ ≤ M * (ε + δ) ∧
    ‖(∑ j ∈ range N, fderiv ℝ (B j) x) - fderiv ℝ V x‖ ≤ M * (ε + δ) := by
  rw [← heq.eq_of_nhds, ← heq.fderiv_eq, fderiv_fun_sum (fun j hj => hd j (mem_range.mp hj))]
  exact ⟨compare_sums hε hδ hN hK hM (fun j hj => (h j hj).1),
    compare_sums hε hδ hN hK hM (fun j hj => (h j hj).2)⟩

end Comparison

end Kirchhoff.Slow.Increments
