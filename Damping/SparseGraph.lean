module

public import Damping.StringDefs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A graph-norm criterion for a real string trajectory

For pointwise continuous coefficients, local summable bounds for the full
graph density yield graph-norm continuity by dominated convergence. This
argument uses the counting measure on all natural numbers, including zero.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Damping.Sparse

/-- Full squared graph contribution at a single Fourier index. -/
noncomputable def graph (n : ℕ) (u v : ℝ) : ℝ :=
  ‖u‖ ^ 2 + Local.density (n : ℝ) u v

theorem graph_nonneg (n : ℕ) (u v : ℝ) : 0 ≤ graph n u v := by
  unfold graph Local.density
  positivity

private theorem square_difference (x y : ℝ) :
    (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  linarith only [sq_nonneg (x + y)]

theorem graph_diff_le (n : ℕ) (u v U V : ℝ) :
    graph n (u - U) (v - V) ≤ 2 * (graph n u v + graph n U V) := by
  simp only [graph, Local.density, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_sub]
  have h := add_le_add (square_difference ((n : ℝ) * u) ((n : ℝ) * U))
    (square_difference v V)
  linarith only [square_difference u U,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + (n : ℝ) by positivity)]

/-- Index zero is handled separately by the extension by zero. -/
theorem graph_le_weight {n : ℕ} (hn : 1 ≤ n) (u v : ℝ) :
    graph n u v ≤ 2 * ((1 + (n : ℝ)) * (((n : ℝ) * u) ^ 2 + v ^ 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : u ^ 2 ≤ ((n : ℝ) * u) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn')
  have hd : u ^ 2 ≤ (1 + (n : ℝ)) * (((n : ℝ) * u) ^ 2 + v ^ 2) :=
    (hu.trans (le_add_of_nonneg_right (sq_nonneg v))).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  simp only [graph, Local.density, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  linarith only [hd]

theorem domain_of_graph_bound {u v g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n, graph n (u n) (v n) ≤ g n) :
    Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) u v := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (measurable_of_countable _).aestronglyMeasurable,
    integrable_count_iff.mpr ?_, integrable_count_iff.mpr ?_⟩
  · have hs : Summable (fun n => ‖u n‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hg
      exact (le_add_of_nonneg_right (by unfold Local.density; positivity :
        0 ≤ Local.density (n : ℝ) (u n) (v n))).trans (h n)
    exact hs.norm
  · have hs : Summable (fun n : ℕ => Local.density (n : ℝ) (u n) (v n)) := by
      refine Summable.of_nonneg_of_le (fun n => by unfold Local.density; positivity)
        (fun n => ?_) hg
      exact (le_add_of_nonneg_left (sq_nonneg ‖u n‖)).trans (h n)
    exact hs.norm

/-- An integrable graph majorant need only work on a neighborhood of
the time under consideration, relative to the interval of existence. -/
theorem continuous_graph_of_local_bound {u v : ℝ → ℕ → ℝ} {t : ℝ} {J : Set ℝ}
    (ht : t ∈ J) (hu : ∀ n, ContinuousWithinAt (fun s => u s n) J t)
    (hv : ∀ n, ContinuousWithinAt (fun s => v s n) J t)
    {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ᶠ s in 𝓝[J] t, ∀ n, graph n (u s n) (v s n) ≤ g n) :
    Tendsto (fun s => ∫ n : ℕ, graph n (u s n - u t n) (v s n - v t n) ∂Measure.count)
      (𝓝[J] t) (𝓝 0) := by
  have ht' : ∀ n, graph n (u t n) (v t n) ≤ g n :=
    mem_of_mem_nhdsWithin ht h
  let F : ℝ → ℕ → ℝ := fun s n => graph n (u s n - u t n) (v s n - v t n)
  have hb : ∀ᶠ s in 𝓝[J] t, ∀ᵐ n ∂Measure.count, ‖F s n‖ ≤ 4 * g n := by
    filter_upwards [h] with s hs
    refine ae_of_all _ fun n => ?_
    unfold F
    rw [Real.norm_of_nonneg (graph_nonneg _ _ _)]
    exact (graph_diff_le n _ _ _ _).trans (by linarith only [hs n, ht' n])
  have hl : ∀ᵐ n ∂Measure.count, Tendsto (fun s => F s n) (𝓝[J] t) (𝓝 0) := by
    refine ae_of_all _ fun n => ?_
    have hc : ContinuousWithinAt (fun s => F s n) J t := by
      have h₁ := hu n
      have h₂ := hv n
      simp only [F, graph, Local.density, smul_eq_mul]
      fun_prop
    have hf : F t n = 0 := by simp [F, graph, Local.density]
    simpa only [hf] using hc.tendsto
  have hi : Integrable (fun n => 4 * g n) Measure.count :=
    integrable_count_iff.mpr (hg.mul_left 4).norm
  have htend := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0 : ℝ)) _ (Eventually.of_forall fun s =>
      (measurable_of_countable _).aestronglyMeasurable) hb hi hl
  simpa only [integral_zero] using htend

end Damping.Sparse
