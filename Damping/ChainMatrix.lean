module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Passive tests of the first Kirchhoff switch

Positive determinant-one maps strictly increase the product of the two
coordinates on all nonzero vectors, including those with opposite signs.
This rules out decay at both ends without a cone iteration.
-/

noncomputable section
namespace Damping.Chain

open Filter Matrix
open scoped Topology

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Pair := ℝ × ℝ

def move (M : Mat) (z : Pair) : Pair :=
  (M 0 0 * z.1 + M 0 1 * z.2, M 1 0 * z.1 + M 1 1 * z.2)

@[simp] theorem move_one (z : Pair) : move 1 z = z := by
  simp [move]

theorem move_mul (M N : Mat) (z : Pair) : move (M*N) z = move M (move N z) := by
  ext <;> simp only [move, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def Positive (M : Mat) : Prop := ∀ i j, 0 < M i j

theorem Positive.mul {M N : Mat} (hM : Positive M) (hN : Positive N) : Positive (M * N) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_pos (mul_pos (hM _ _) (hN _ _)) (mul_pos (hM _ _) (hN _ _))

theorem Positive.trace_gt_two {M : Mat} (hM : Positive M) (hd : M.det = 1) :
    2 < M.trace := by
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two]
  by_contra! h
  have hl := add_pos (hM 0 0) (hM 1 1)
  have hu := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 + (M 0 0 + M 1 1) by linarith)
  nlinarith only [hu, sq_nonneg (M 0 0 - M 1 1), hd, mul_pos (hM 0 1) (hM 1 0)]

theorem product_increment (M : Mat) (hd : M.det = 1) (z : Pair) :
    M 0 0 * ((move M z).1 * (move M z).2 - z.1*z.2) =
      M 1 0 * (move M z).1 ^ 2 + M 0 1 * z.2 ^ 2 := by
  rw [Matrix.det_fin_two] at hd
  simp only [move]
  linear_combination (M 0 0 * z.1 + M 0 1 * z.2) * z.2 * hd

theorem Positive.product_lt {M : Mat} (hM : Positive M) (hd : M.det = 1)
    {z : Pair} (hz : z ≠ 0) : z.1 * z.2 < (move M z).1 * (move M z).2 := by
  have h₁ := hM 0 0
  have h₂ := hM 0 1
  have h₃ := hM 1 0
  apply sub_pos.mp
  apply (mul_pos_iff_of_pos_left h₁).mp
  rw [product_increment M hd z]
  by_cases hb : z.2 = 0
  · have ha : z.1 ≠ 0 := fun he => hz (Prod.ext he hb)
    have hx : (move M z).1 ≠ 0 := by
      simpa [move, hb] using mul_ne_zero h₁.ne' ha
    exact add_pos_of_pos_of_nonneg (mul_pos h₃ (sq_pos_of_ne_zero hx))
      (mul_nonneg h₂.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h₃.le (sq_nonneg _))
      (mul_pos h₂ (sq_pos_of_ne_zero hb))

/-- Every step may have its own positive matrix of determinant one. -/
theorem zero_of_two_limits {M : ℤ → Mat} (hp : ∀ i, Positive (M i))
    (hd : ∀ i, (M i).det = 1) {z : ℤ → Pair}
    (hs : ∀ i, z (i+1) = move (M i) (z i))
    (hbot : Tendsto (fun i => (z i).1 * (z i).2) atBot (𝓝 0))
    (htop : Tendsto (fun i => (z i).1 * (z i).2) atTop (𝓝 0)) :
    ∀ i, z i = 0 := by
  have hm : Monotone (fun i => (z i).1 * (z i).2) := by
    apply monotone_int_of_le_succ
    intro i
    rw [hs]
    by_cases h : z i = 0
    · simp [h, move]
    exact ((hp i).product_lt (hd i) h).le
  intro i
  by_contra hn
  have h := (hp i).product_lt (hd i) hn
  rw [← hs i] at h
  exact (not_lt_of_ge ((hm.ge_of_tendsto htop (i+1)).trans (hm.le_of_tendsto hbot i))) h

theorem zero_of_decay {M : ℤ → Mat} (hp : ∀ i, Positive (M i))
    (hd : ∀ i, (M i).det = 1) {z : ℤ → Pair}
    (hs : ∀ i, z (i+1) = move (M i) (z i))
    (hbot : Tendsto z atBot (𝓝 0)) (htop : Tendsto z atTop (𝓝 0)) :
    ∀ i, z i = 0 :=
  zero_of_two_limits hp hd hs (by simpa using hbot.fst_nhds.mul hbot.snd_nhds)
    (by simpa using htop.fst_nhds.mul htop.snd_nhds)

theorem trace_squared (M : Mat) (hd : M.det = 1) : (M*M).trace = M.trace^2 - 2 := by
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

/-- The second row is recovered from the detuned Wronskian identity. -/
theorem trace_difference {M : Mat} (hd : M.det = 1) {d U V : ℝ}
    (hU : M 1 0 = d * U) (hV : M 1 1 = 1 + d * V) :
    M 1 1 * (M.trace - 2) = d * (M 0 1 * U + d * V^2) := by
  rw [Matrix.trace_fin_two, hV]
  rw [Matrix.det_fin_two, hU, hV] at hd
  linear_combination hd

theorem negative_detuning {M : Mat} (hd : M.det = 1) {d U V : ℝ}
    (hU : M 1 0 = d * U) (hV : M 1 1 = 1 + d * V)
    (h : d < 0) (hu : 0 < M 0 1 * U + d * V^2)
    (ha : 0 < M 0 0) (hb : 0 < M 1 1) :
    |M.trace| < 2 ∧ |(M*M).trace| < 2 := by
  have ht : 0 < M.trace := by rw [Matrix.trace_fin_two]; exact add_pos ha hb
  have lt : M.trace < 2 := by
    by_contra! hg
    have hn := mul_nonneg hb.le (sub_nonneg.mpr hg)
    rw [trace_difference hd hU hV] at hn
    exact (mul_neg_of_neg_of_pos h hu).not_ge hn
  rw [trace_squared M hd, abs_of_pos ht, abs_lt]
  exact ⟨lt, by linarith only [sq_pos_of_pos ht],
    by nlinarith only [mul_pos (sub_pos.mpr lt) (add_pos (by norm_num : (0:ℝ)<2) ht)]⟩

theorem positive_detuning {M : Mat} {d U : ℝ} (hU : M 1 0 = d * U)
    (h : 0 < d) (hu : 0 < U) (ha : 0 < M 0 0) (hb : 0 < M 0 1)
    (hc : 0 < M 1 1) : Positive M := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hU.symm ▸ mul_pos h hu
  · exact hc

end Damping.Chain
