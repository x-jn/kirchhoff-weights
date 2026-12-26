module

public import Weights.PhaseLines

@[expose] public section

/-!
# Stability at an inner endpoint with different earlier histories

In the final return block each missing factor costs at least exp(2 μ).
Area telescoping gives a second factor of this decay. Only the common
suffix requires a comparison of the individual transfers.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade.Directions Finset
open scoped RealInnerProductSpace InnerProduct

local instance : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {T U : ℕ → Op} {g h : ℕ → ℝ} {B c C μ : ℝ} {e : Plane} {N M n r : ℕ}

theorem divisor_growth (hstep : ∀ j, r ≤ j → j < r+n → Real.exp (2*μ) ≤ g j) :
    Real.exp (2*μ*n) ≤ divisor g r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, divisor_succ]
    have h := ih (fun j hj hk => hstep j hj (by omega))
    exact mul_le_mul h (hstep _ (by omega) (by omega)) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans h)

/-- Returns counted backwards from the inner end. -/
theorem prepared_tail (hg : ∀ j, 1 ≤ g j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hp : Pull T g N e c)
    (hn : n ≤ N) (hs : ∀ j, N-n ≤ j → j < N → Real.exp (2*μ) ≤ g j) (hr : r ≤ n) :
    ‖prepared T N e (N-r)‖ ≤ B / c * Real.exp (-2*μ*r) := by
  have hu := prepared_bound hg hc hb hp (Nat.sub_le N r)
  rw [show N-(N-r) = r by omega] at hu
  have hD := divisor_growth (g := g) (μ := μ) (r := N-r) (n := r)
    (fun j hj hk => hs j (by omega) (by omega))
  rw [show -2*μ*(r : ℝ) = -(2*μ*r) by ring, Real.exp_neg]
  exact hu.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hD) (by positivity))

/-- The area between two vectors with unit projection on e is exactly
their distance when e is a unit vector. -/
theorem area_normalized {x y : Plane} (he : ‖e‖ = 1)
    (hx : ⟪e,x⟫ = 1) (hy : ⟪e,y⟫ = 1) :
    ‖x-y‖ = |orient.areaForm x y| := by
  have h₀ : ⟪x-y,e⟫ = 0 := by rw [real_inner_comm, inner_sub_right, hx, hy, sub_self]
  have h₁ := orient.inner_mul_inner_add_areaForm_mul_areaForm (x-y) e e
  rw [h₀, zero_mul, zero_add, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h₁
  have h₂ : |orient.areaForm (x-y) e| = ‖x-y‖ := by
    apply (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, pow_two]
    exact h₁
  have h₃ : orient.areaForm (x-y) x = orient.areaForm x y := by
    rw [map_sub, LinearMap.sub_apply, orient.areaForm_apply_self, zero_sub,
      orient.areaForm_swap y, neg_neg]
  have h₄ := orient.inner_mul_inner_add_areaForm_mul_areaForm (x-y) e x
  rw [h₀, zero_mul, zero_add, hx, mul_one, h₃] at h₄
  have h₅ := congrArg abs h₄
  rw [abs_mul, h₂, abs_of_nonneg (sq_nonneg ‖x-y‖), pow_two] at h₅
  by_cases hh : x-y = 0
  · rw [sub_eq_zero.mp hh, sub_self, norm_zero, orient.areaForm_apply_self, abs_zero]
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr hh) h₅).symm

theorem area_step (P Q : Op) (hd : P.det = 1) (x y : Plane) :
    orient.areaForm (P x) (Q y) =
      orient.areaForm x y + orient.areaForm (P x) ((Q-P) y) := by
  have heq : Q y = P y + (Q-P) y := by
    change Q y = P y + (Q y - P y)
    abel
  rw [heq, map_add, area_map, hd, one_mul]

private theorem suffix_error_bound {x y : Plane} {P Q : Op} (hC : 0 ≤ C)
    (hx : ‖x‖ ≤ C * Real.exp (-2*μ*r)) (hy : ‖y‖ ≤ C * Real.exp (-2*μ*(r+1))) :
    |orient.areaForm x ((Q-P) y)| ≤
      C^2 * Real.exp (2*μ) * (Real.exp (-4*μ*(r+1)) * ‖Q-P‖) := by
  have hh := ((Q-P).le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  refine (orient.abs_areaForm_le _ _).trans
    ((mul_le_mul hx hh (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [show C * Real.exp (-2*μ*r) * (‖Q-P‖ * (C * Real.exp (-2*μ*(r+1)))) =
    C^2 * (Real.exp (-2*μ*r) * Real.exp (-2*μ*(r+1))) * ‖Q-P‖ by ring,
    ← Real.exp_add, show -2*μ*r + -2*μ*(r+1) = 2*μ + -4*μ*(r+1) by ring,
    Real.exp_add]
  ring

/-- The two histories can have different lengths. The first transfer
in the sum is the one nearest the inner end. -/
theorem suffix_area {x y : ℕ → Plane}
    (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hd : ∀ r < n, (T r).det = 1)
    (hT : ∀ r < n, x r = T r (x (r+1))) (hU : ∀ r < n, y r = U r (y (r+1)))
    (hx : ∀ r ≤ n, ‖x r‖ ≤ C * Real.exp (-2*μ*r))
    (hy : ∀ r ≤ n, ‖y r‖ ≤ C * Real.exp (-2*μ*r)) :
    |orient.areaForm (x 0) (y 0)| ≤
      C^2 * Real.exp (2*μ) * (Real.exp (-4*μ*n) +
        ∑ r ∈ range n, Real.exp (-4*μ*(r+1)) * ‖U r - T r‖) := by
  have hu (m : ℕ) (hm : m ≤ n) :
      |orient.areaForm (x 0) (y 0)| ≤ |orient.areaForm (x m) (y m)| +
        C^2 * Real.exp (2*μ) *
          ∑ r ∈ range m, Real.exp (-4*μ*(r+1)) * ‖U r - T r‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ha : |orient.areaForm (x m) (y m)| ≤ |orient.areaForm (x (m+1)) (y (m+1))| +
          C^2 * Real.exp (2*μ) * (Real.exp (-4*μ*(m+1)) * ‖U m-T m‖) := by
        rw [hT m hm, hU m hm, area_step _ _ (hd m hm), ← hT m hm]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        apply suffix_error_bound hC (hx m (by omega))
        simpa only [Nat.cast_succ] using hy (m+1) hm
      refine (ih (by omega)).trans ?_
      rw [sum_range_succ, mul_add]
      linarith
  have hb : |orient.areaForm (x n) (y n)| ≤ C^2 * Real.exp (2*μ) * Real.exp (-4*μ*n) := by
    refine (orient.abs_areaForm_le _ _).trans
      ((mul_le_mul (hx n le_rfl) (hy n le_rfl) (norm_nonneg _) (by positivity)).trans ?_)
    rw [show C * Real.exp (-2*μ*n) * (C * Real.exp (-2*μ*n)) =
        C^2 * (Real.exp (-2*μ*n) * Real.exp (-2*μ*n)) by ring, ← Real.exp_add,
      show -2*μ*n + -2*μ*n = -4*μ*n by ring]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))
      (Real.exp_pos _).le
  rw [mul_add]
  exact (hu n le_rfl).trans (add_le_add hb le_rfl)

/-- Lines (iv). No agreement of nodes, phases or expansion factors
before the final block of n returns is needed. -/
theorem prepared_suffix (he : ‖e‖ = 1) (hμ : 0 ≤ μ)
    (hg : ∀ j, 1 ≤ g j) (hh : ∀ j, 1 ≤ h j) (hB : 0 < B) (hc : 0 < c)
    (hb : ScaledBound T g N B) (hb' : ScaledBound U h M B)
    (hp : Pull T g N e c) (hq : Pull U h M e c)
    (hd : ∀ j, (T j).det = 1) (hd' : ∀ j, (U j).det = 1)
    (hn : n ≤ N) (hm : n ≤ M)
    (hs : ∀ j, N-n ≤ j → j < N → Real.exp (2*μ) ≤ g j)
    (hs' : ∀ j, M-n ≤ j → j < M → Real.exp (2*μ) ≤ h j) :
    ‖prepared T N e N - prepared U M e M‖ ≤
      (B/c)^2 * Real.exp (2*μ) * (Real.exp (-4*μ*n) +
        ∑ r ∈ range n, Real.exp (-4*μ*(r+1)) * ‖U (M-(r+1)) - T (N-(r+1))‖) := by
  rw [area_normalized he (prepared_normed hd he N) (prepared_normed hd' he M)]
  refine suffix_area (T := fun r => T (N-(r+1))) (U := fun r => U (M-(r+1)))
    (x := fun r => prepared T N e (N-r)) (y := fun r => prepared U M e (M-r))
    hμ (by positivity) (fun _ _ => hd _) ?_ ?_
    (fun _ hr => prepared_tail hg hB hc hb hp hn hs hr)
    (fun _ hr => prepared_tail hh hB hc hb' hq hm hs' hr)
  · intro r hr
    rw [← prepared_step, show N-(r+1)+1 = N-r by omega]
  · intro r hr
    rw [← prepared_step, show M-(r+1)+1 = M-r by omega]

end Kirchhoff.Weights.Phase
