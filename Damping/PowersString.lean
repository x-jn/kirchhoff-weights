module

public import Damping.StringDefs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The classical string as a special spectral measure

All smoothness tests here use positive powers. At the finitely many low
indices, and specifically at the extra zero slot, convergence follows
separately. A Dirichlet datum always has zero in that slot.
-/

noncomputable section

open Set Filter MeasureTheory

namespace Damping.Powers

variable {u₀ v₀ : ℕ → ℝ}

/-- The two squared initial norms with exponents 3 and 1 suffice for
the whole graph. The proof uses no zero-frequency lower bound. -/
theorem string_graph
    (hu : Summable (fun n : ℕ => (n : ℝ)^3 * (u₀ n)^2))
    (hv : Summable (fun n : ℕ => (n : ℝ) * (v₀ n)^2)) :
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) u₀ v₀ := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (measurable_of_countable _).aestronglyMeasurable, ?_, ?_⟩
  · have hdisp : Summable (fun n => ‖u₀ n‖ ^ 2) := by
      apply hu.of_norm_bounded_eventually_nat
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hnr)
    exact integrable_count_iff.mpr hdisp.norm
  · have hden : Summable (fun n : ℕ => Local.density (n : ℝ) (u₀ n) (v₀ n)) := by
      apply ((hu.add hv).mul_left 2).of_norm_bounded_eventually_nat
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [Local.density, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [abs_of_nonneg (by positivity)]
      have h := mul_le_mul_of_nonneg_right (show 1 + (n : ℝ) ≤ 2*n by linarith)
        (add_nonneg (sq_nonneg ((n : ℝ)*u₀ n)) (sq_nonneg (v₀ n)))
      linarith only [h]
    exact integrable_count_iff.mpr hden.norm

theorem smooth_graph (hu : String.SmoothData u₀) (hv : String.SmoothData v₀) :
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) u₀ v₀ := by
  apply string_graph
  · have h := hu (3/4) (by norm_num)
    rw [show (4 : ℝ)*(3/4) = ↑(3 : ℕ) by norm_num] at h
    simpa only [Real.rpow_natCast] using h
  · simpa only [show (4 : ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] using
      hv (1/4) (by norm_num)

/-- The zero slot is fixed and all the genuine sine modes occur. -/
def EverySmoothGlobal (γ : ℝ → ℝ) : Prop :=
  ∀ u₀ v₀ : ℕ → ℝ, u₀ 0 = 0 → v₀ 0 = 0 →
    String.SmoothData u₀ → String.SmoothData v₀ →
      ∃ u v, String.Solves γ (Ici 0) u₀ v₀ u v

end Damping.Powers
