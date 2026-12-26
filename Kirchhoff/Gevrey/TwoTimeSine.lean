module

public import Kirchhoff.Gevrey.Necessary

@[expose] public section

/-!
# Two-time estimate in the original sine coordinates

The coefficient uses the Lebesgue integral of the squared spatial
derivative. Its derivative at the initial time is taken from the right.
-/

noncomputable section
namespace Kirchhoff.Necessary

open Real Set Filter MeasureTheory

variable {T : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- Each modal energy is controlled by its actual initial sine coefficients,
with physical frequency n + 1. The estimate includes vanishing modes
of the data and applies on the whole half-open lifespan. -/
theorem two_time_sine (hu : SmoothSolution u T u₀ u₁) {h t : ℝ}
    (hh : 0 < h) (hhT : h < T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    let c := fun v => 1 + strain (u v)
    let b₀ := derivWithin c (Ici 0) 0 / (2 * c 0 * √(c 0))
    let C := √(1 + 2 * doubledEnergy u 0)
    coeff (velocity u t) n ^ 2 + freq n ^ 2 * coeff (u t) n ^ 2 ≤
      C * (coeff u₁ n ^ 2 + freq n ^ 2 * coeff u₀ n ^ 2) *
        exp ((|b₀| + I T u h) / freq n + (C - 1) * freq n * h) := by
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hh.trans hhT⟩
  have hd : HasDerivWithinAt (fun v => 1 + strain (u v))
      (Comparison.stiffness' T u 0) (Ici 0) 0 := by
    refine (Comparison.stiffness_hasDeriv hu h₀).congr_of_eventuallyEq_of_mem ?_ h₀.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₀.2)]
      with v hv hvT using (Comparison.stiffness_eq hu ⟨hv, hvT⟩).symm
  have hx : coeff (u 0) n = coeff u₀ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).1
  have hv : coeff (velocity u 0) n = coeff u₁ n :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (fun z => z * sine n x) (hu.initial x (Ioo_subset_Icc_self hx)).2
  simpa only [Flow.e, Flow.C, Flow.b, Flow.physical, hx, hv,
    Comparison.stiffness_eq hu h₀, hd.derivWithin (uniqueDiffOn_Ici _ _ h₀.1)]
    using two_time hu hh hhT n ht

end Kirchhoff.Necessary
