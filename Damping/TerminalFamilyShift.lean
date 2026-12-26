module

public import Damping.SineDissipation

@[expose] public section

/-!
# Removing the zero slot

Pass from the count-measure solution indexed by all nonnegative
integers to the actual positive-frequency Dirichlet spectrum, preserving
graph continuity, the initial data and the pointwise strain.
-/

noncomputable section
namespace Damping.String

open Kirchhoff MeasureTheory Set Filter
open scoped Topology

private theorem integrable_shift (f : ℕ → ℝ) :
    Integrable (fun n => f (n+1)) Measure.count ↔ Integrable f Measure.count := by
  rw [integrable_count_iff,integrable_count_iff]
  exact summable_nat_add_iff (f := fun n => ‖f n‖) 1

private theorem integral_shift (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∫ n, f n ∂Measure.count) = ∫ n, f (n+1) ∂Measure.count := by
  by_cases hi : Integrable f Measure.count
  · have hs : Summable f := (integrable_count_iff.mp hi).of_norm
    rw [integral_countable hi,integral_countable ((integrable_shift _).mpr hi)]
    simpa only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,hf,
      zero_add] using hs.tsum_eq_zero_add
  rw [integral_undef hi,integral_undef (mt (integrable_shift _).mp hi)]

theorem strain_positive_modes (u : ℝ → ℕ → ℝ) (t : ℝ) :
    Local.strain Measure.count freq (positiveModes u t) =
      Local.strain Measure.count (fun n : ℕ => (n : ℝ)) (u t) := by
  simpa only [positiveModes,Local.strain,freq_cast] using
    (integral_shift (fun n : ℕ => ‖(n : ℝ) • u t n‖^2) (by simp)).symm

theorem Solves.positive {u v : ℝ → ℕ → ℝ} {x y : ℕ → ℝ} {g : ℝ → ℝ} {T : ℝ}
    (hs : Solves g (Ico 0 T) x y u v) :
    Local.IsSolution Measure.count freq (g ∘ freq) (fun r => 1+r) (Ico 0 T) 0
      (fun n => x (n+1)) (fun n => y (n+1)) (positiveModes u) (positiveModes v) := by
  refine ⟨hs.2.2.start,fun t ht => ?_,fun t ht => ?_,Measure.ae_count_iff.mpr fun n => ?_⟩
  · have hd := hs.2.2.domain _ ht
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,
      (measurable_of_countable _).aestronglyMeasurable,(integrable_shift _).mpr hd.disp,?_⟩
    simpa only [positiveModes,freq_cast] using
      (integrable_shift (fun n : ℕ => Local.density (n : ℝ) (u t n) (v t n))).mpr hd.weighted
  · apply (hs.2.2.cont t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs'
    simpa only [positiveModes,freq_cast] using
      integral_shift (fun n : ℕ => ‖u s n - u t n‖ ^ 2 +
        Local.density (n : ℝ) (u s n - u t n) (v s n - v t n))
        (by simp [(hs.zero_slot hs').1,(hs.zero_slot hs').2,
          (hs.zero_slot ht).1,(hs.zero_slot ht).2,Local.density])
  · simp only [Function.comp_apply,strain_positive_modes]
    rw [← freq_cast n]
    exact hs.mode (n+1)

end Damping.String
