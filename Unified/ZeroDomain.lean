module

public import Unified.ZeroData
public import Damping.PowersString

@[expose] public section

/-!
# The graph norm and Fourier data

The spectral graph domain uses an extra displacement norm and the factor
1 + ω. On the counting measure its finiteness is equivalent to square
summability with weights n³ and n. The zero slot is retained in the
graph and is required to vanish only for the Dirichlet identification.
-/

noncomputable section
namespace Kirchhoff.Threshold.Zero

open Weights Set MeasureTheory

variable {p q : ℕ → ℝ} {f g : ℝ → ℝ}

/-- Count-measure graph membership with exact powers. -/
theorem domain_iff :
    Damping.Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) p q ↔
      Summable (fun n : ℕ => (n : ℝ)^3 * p n ^ 2) ∧
      Summable (fun n : ℕ => (n : ℝ) * q n ^ 2) := by
  refine ⟨fun h => ?_, fun h => Damping.Powers.string_graph h.1 h.2⟩
  have hm := integrable_count_iff.mp h.weighted
  have he (n : ℕ) : (n : ℝ)^3 * p n ^ 2 + (n : ℝ) * q n ^ 2 ≤
      ‖Damping.Local.density (n : ℝ) (p n) (q n)‖ := by
    simp only [Damping.Local.density,smul_eq_mul,Real.norm_eq_abs,sq_abs]
    rw [abs_of_nonneg (by positivity)]
    linarith only [sq_nonneg ((n : ℝ) * p n),sq_nonneg (q n)]
  exact ⟨Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => (le_add_of_nonneg_right (show 0 ≤ (n : ℝ) * q n ^ 2 by positivity)).trans (he n)) hm,
    Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => (le_add_of_nonneg_left (show 0 ≤ (n : ℝ)^3 * p n ^ 2 by positivity)).trans (he n)) hm⟩

/-- The unweighted data of a string are exactly the square-summable
sequences with vanishing dummy component. -/
theorem exists_data_iff : (∃ f, MemLp f 2 stringMeasure ∧ data f = p) ↔
    p 0 = 0 ∧ Summable (fun n => p n ^ 2) := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨rfl,(summable_nat_add_iff 1).mp (summable_sq_coeff hf)⟩
  · rintro ⟨h₀,hs⟩
    obtain ⟨f,hf,he⟩ := exists_coeff (a := fun n => p (n+1)) ((summable_nat_add_iff 1).mpr hs)
    refine ⟨f,hf,?_⟩
    funext n
    cases n with
    | zero => exact h₀.symm
    | succ n => exact he n

theorem domain_data (hp : p 0 = 0) (hq : q 0 = 0)
    (h : Damping.Local.InDomain Measure.count (fun n : ℕ => (n : ℝ)) p q) :
    ∃ f g, MemLp f 2 stringMeasure ∧ MemLp g 2 stringMeasure ∧ data f = p ∧ data g = q := by
  have hu : Summable (fun n => p n ^ 2) := by
    simpa only [Real.norm_eq_abs,sq_abs,abs_pow] using
      integrable_count_iff.mp h.disp
  have hv : Summable (fun n => q n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (integrable_count_iff.mp h.weighted)
    simp only [Damping.Local.density,smul_eq_mul,Real.norm_eq_abs,sq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  obtain ⟨f,hf,he⟩ := exists_data_iff.mpr ⟨hp,hu⟩
  obtain ⟨g,hg,he'⟩ := exists_data_iff.mpr ⟨hq,hv⟩
  exact ⟨f,g,hf,hg,he,he'⟩

end Kirchhoff.Threshold.Zero

