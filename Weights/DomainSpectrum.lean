module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

/-!
# Real spectral points detected by a pair of test functions

For a self-adjoint, possibly unbounded operator, a small residual at a real parameter
forces a nearby real spectral point. We prove this directly with bounded inverses.
In particular the proof needs neither a basis of eigenvectors nor compact resolvent.

At a resolvent point s, write R = (A - s I)⁻¹ and r = ‖R‖⁻¹. If both s+r and s-r
were resolvent points, applying their inverses to y - r² R² y would give an improved
upper bound for ‖R‖. This contradicts the definition of the operator norm.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded everywhere-defined inverse for the shift of a possibly unbounded
operator, with both identities stated in the operator graph. -/
structure IsRealResolvent (A : E →ₗ.[ℝ] E) (s : ℝ) (R : E →L[ℝ] E) : Prop where
  right : ∀ y, (R y, y + s • R y) ∈ A.graph
  left : ∀ {x z}, (x, z) ∈ A.graph → R (z - s • x) = x

/-- Real spectral values of a partially defined operator. -/
def operatorSpectrum (A : E →ₗ.[ℝ] E) : Set ℝ :=
  {s | ¬ ∃ R, IsRealResolvent A s R}

/-- Nonnegative frequencies whose squares are spectral values of the operator. -/
def frequencySpectrum (A : E →ₗ.[ℝ] E) : Set ℝ :=
  {ω | 0 ≤ ω ∧ ω ^ 2 ∈ operatorSpectrum A}

/-- Bounded covering radius at all sufficiently large real frequencies. -/
def RelativelyDense (S : Set ℝ) : Prop :=
  ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ ≤ r → ∃ ω ∈ S, |ω - r| ≤ C

/-- Nonnegative quadratic form on the whole operator domain. -/
def OperatorNonnegative (A : E →ₗ.[ℝ] E) : Prop :=
  ∀ x z, (x, z) ∈ A.graph → 0 ≤ ⟪z, x⟫_ℝ

variable {A : E →ₗ.[ℝ] E} {s : ℝ} {R : E →L[ℝ] E}

namespace IsRealResolvent

/-- The operator norm of the resolvent controls each test separately. -/
theorem norm_le (hR : IsRealResolvent A s R) {x z : E} (hx : (x, z) ∈ A.graph) :
    ‖x‖ ≤ ‖R‖ * ‖z - s • x‖ := by
  have hh := R.le_opNorm (z - s • x)
  rwa [hR.left hx] at hh

private theorem shifted_eq (hR : IsRealResolvent A s R)
    {r : ℝ} {Q : E →L[ℝ] E} (hQ : IsRealResolvent A (s + r) Q) (y : E) :
    Q (y - r ^ 2 • R (R y)) = R y + r • R (R y) := by
  have h := A.graph.add_mem (hR.right y) (A.graph.smul_mem r (hR.right (R y)))
  change (R y + r • R (R y), y + s • R y + r • (R y + s • R (R y))) ∈ A.graph at h
  have he : y + s • R y + r • (R y + s • R (R y)) -
      (s + r) • (R y + r • R (R y)) = y - r ^ 2 • R (R y) := by module
  rw [← he]
  exact hQ.left h

private theorem shifted_sum (hR : IsRealResolvent A s R)
    {r : ℝ} {Q P : E →L[ℝ] E} (hQ : IsRealResolvent A (s + r) Q)
    (hP : IsRealResolvent A (s - r) P) (y : E) :
    2 * ‖R y‖ ≤ (‖Q‖ + ‖P‖) * ‖y - r ^ 2 • R (R y)‖ := by
  rw [sub_eq_add_neg] at hP
  have h₁ := hR.shifted_eq hQ y
  have h₂ := hR.shifted_eq hP y
  rw [neg_sq, neg_smul] at h₂
  let v := y - r ^ 2 • R (R y)
  have he : Q v + P v = (2 : ℝ) • R y := by
    dsimp only [v]
    rw [h₁, h₂]
    module
  calc
    _ = ‖Q v + P v‖ := by rw [he, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ ‖Q v‖ + ‖P v‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖v‖ + ‖P‖ * ‖v‖ := add_le_add (Q.le_opNorm v) (P.le_opNorm v)
    _ = _ := (add_mul _ _ _).symm

variable [CompleteSpace E]

/-- The resolvent of a self-adjoint operator at a real point is symmetric. -/
theorem symmetric (hR : IsRealResolvent A s R) (hA : IsSelfAdjoint A) (x y : E) :
    ⟪x, R y⟫_ℝ = ⟪R x, y⟫_ℝ := by
  have hs := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hs
  obtain ⟨i, hi, hi'⟩ := A.mem_graph_iff.mp (hR.right x)
  obtain ⟨j, hj, hj'⟩ := A.mem_graph_iff.mp (hR.right y)
  change (i : E) = R x at hi
  change A i = x + s • R x at hi'
  change (j : E) = R y at hj
  change A j = y + s • R y at hj'
  have h := hs i j
  rw [hi', hj', hi, hj, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at h
  exact add_right_cancel h

private theorem defect_sq (hR : IsRealResolvent A s R) (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r * ‖R‖ = 1) (y : E) :
    ‖y - r ^ 2 • R (R y)‖ ^ 2 ≤ ‖y‖ ^ 2 - r ^ 2 * ‖R y‖ ^ 2 := by
  have hbound : ‖r ^ 2 • R (R y)‖ ^ 2 ≤ r ^ 2 * ‖R y‖ ^ 2 := by
    rw [norm_smul_of_nonneg (sq_nonneg _), mul_pow]
    calc
      _ ≤ (r ^ 2) ^ 2 * (‖R‖ * ‖R y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2)
          (sq_nonneg _)
      _ = r ^ 2 * ‖R y‖ ^ 2 * (r * ‖R‖) ^ 2 := by ring
      _ = _ := by rw [hr]; ring
  rw [norm_sub_sq_real, real_inner_smul_right, hR.symmetric hA y (R y),
    real_inner_self_eq_norm_sq]
  linarith

/-- One of the two real endpoints at distance r = ‖R‖⁻¹ belongs to the spectrum. -/
theorem endpoint_mem (hR : IsRealResolvent A s R) (hA : IsSelfAdjoint A)
    {r : ℝ} (hr : r * ‖R‖ = 1) :
    s + r ∈ operatorSpectrum A ∨ s - r ∈ operatorSpectrum A := by
  by_contra! h
  simp only [operatorSpectrum, Set.mem_ofPred_eq, not_not] at h
  obtain ⟨⟨Q, hQ⟩, ⟨P, hP⟩⟩ := h
  let K := ‖Q‖ + ‖P‖
  let d := 4 + K ^ 2 * r ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hK : 0 ≤ K ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
  have hb : ‖R‖ ≤ Real.sqrt (K ^ 2 / d) := by
    apply R.opNorm_le_bound (Real.sqrt_nonneg _)
    intro y
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK, div_mul_eq_mul_div, le_div_iff₀ hd]
    have hh := pow_le_pow_left₀ (by positivity) (hR.shifted_sum hQ hP y) 2
    rw [mul_pow, mul_pow] at hh
    have he := hh.trans (mul_le_mul_of_nonneg_left (hR.defect_sq hA hr y) (sq_nonneg K))
    change 2 ^ 2 * ‖R y‖ ^ 2 ≤ K ^ 2 * _ at he
    dsimp only [d]
    linarith
  have hc := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.sq_sqrt hK, le_div_iff₀ hd] at hc
  have hpos : 0 < ‖R‖ ^ 2 := sq_pos_of_ne_zero (by intro hz; simp [hz] at hr)
  have hcancel : K ^ 2 * (r * ‖R‖) ^ 2 = K ^ 2 := by rw [hr]; ring
  dsimp only [d] at hc
  linarith

end IsRealResolvent

variable [CompleteSpace E]

/-- Two test vectors suffice. This form keeps the real cosine and sine tests
together, so no uniform lower bound on either test separately is needed. -/
theorem operatorSpectrum_near_pair (hA : IsSelfAdjoint A)
    {x y u v : E} (hx : (x, u) ∈ A.graph) (hy : (y, v) ∈ A.graph)
    (hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2)
    {δ : ℝ} (hd : 0 ≤ δ)
    (herr : ‖u - s • x‖ ^ 2 + ‖v - s • y‖ ^ 2 ≤ δ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    ∃ t ∈ operatorSpectrum A, |t - s| ≤ δ := by
  by_cases h : ∃ R, IsRealResolvent A s R
  · obtain ⟨R, hR⟩ := h
    have hmul : 1 ≤ ‖R‖ * δ := by
      apply le_of_sq_le_sq _ (by positivity)
      apply le_of_mul_le_mul_right _ hpos
      calc
        _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by ring
        _ ≤ (‖R‖ * ‖u - s • x‖) ^ 2 + (‖R‖ * ‖v - s • y‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hR.norm_le hx) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hR.norm_le hy) 2)
        _ = ‖R‖ ^ 2 * (‖u - s • x‖ ^ 2 + ‖v - s • y‖ ^ 2) := by ring
        _ ≤ ‖R‖ ^ 2 * (δ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left herr (sq_nonneg _)
        _ = _ := by ring
    have hRpos : 0 < ‖R‖ := by
      by_contra! hn
      have hzero := le_antisymm hn (norm_nonneg R)
      norm_num [hzero] at hmul
    have hinv : ‖R‖⁻¹ ≤ δ := (inv_le_iff_one_le_mul₀ hRpos).mpr (by rwa [mul_comm])
    rcases hR.endpoint_mem hA (inv_mul_cancel₀ hRpos.ne') with h | h
    · exact ⟨s + ‖R‖⁻¹, h, by simpa [abs_of_pos hRpos] using hinv⟩
    · refine ⟨s - ‖R‖⁻¹, h, ?_⟩
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hRpos)]
      exact hinv
  · exact ⟨s, h, by simpa using hd⟩

/-- Passing from the shifted operator to the corresponding frequency removes
one factor of the large parameter from the residual bound. -/
theorem frequencySpectrum_near_pair (hA : IsSelfAdjoint A)
    {x y u v : E} (hx : (x, u) ∈ A.graph) (hy : (y, v) ∈ A.graph)
    (hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hCr : C ≤ r)
    (herr : ‖u - r ^ 2 • x‖ ^ 2 + ‖v - r ^ 2 • y‖ ^ 2 ≤
      (C * r) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    ∃ ω ∈ frequencySpectrum A, |ω - r| ≤ C := by
  obtain ⟨t, ht, hdist⟩ := operatorSpectrum_near_pair hA hx hy hpos
    (mul_nonneg hC hr.le) herr
  have ht0 : 0 ≤ t := by
    have hlo := (abs_le.mp hdist).1
    nlinarith [mul_le_mul_of_nonneg_right hCr hr.le]
  have hw := Real.sqrt_nonneg t
  have hw2 := Real.sq_sqrt ht0
  refine ⟨Real.sqrt t, ⟨hw, by rwa [hw2]⟩, ?_⟩
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ |Real.sqrt t - r| * (Real.sqrt t + r) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw) (abs_nonneg _)
    _ = |(Real.sqrt t - r) * (Real.sqrt t + r)| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hw hr.le)]
    _ = |t - r ^ 2| := by rw [mul_comm, ← sq_sub_sq, hw2]
    _ ≤ _ := hdist

/-- Relative density from the pair of real test functions for every frequency. -/
theorem relativelyDense_of_test_pair (hA : IsSelfAdjoint A) {C : ℝ} (hC : 0 < C)
    (htest : ∀ r : ℝ, 1 ≤ r →
      ∃ x y u v : E, (x, u) ∈ A.graph ∧ (y, v) ∈ A.graph ∧
        0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧
        ‖u - r ^ 2 • x‖ ^ 2 + ‖v - r ^ 2 • y‖ ^ 2 ≤
          (C * r) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    RelativelyDense (frequencySpectrum A) := by
  refine ⟨C, hC, max 1 C, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro r hr
  obtain ⟨h1, h2⟩ := max_le_iff.mp hr
  obtain ⟨x, y, u, v, hx, hy, hpos, herr⟩ := htest r h1
  exact frequencySpectrum_near_pair hA hx hy hpos hC.le (zero_lt_one.trans_le h1) h2 herr

end Kirchhoff.Weights
