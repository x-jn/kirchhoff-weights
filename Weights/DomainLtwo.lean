module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Comparing scalar L² spaces

Restriction from a larger measure is contractive. This gives simultaneous
continuous approximation for finitely many vector spectral measures.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.ScalarL2

open MeasureTheory
open scoped InnerProductSpace unitInterval ENNReal

variable {μ ν : Measure I}

def restrict (h : μ ≤ ν) (f : Lp ℝ 2 ν) : Lp ℝ 2 μ :=
  MemLp.toLp f (MemLp.mono_measure h (Lp.memLp f))

theorem restrict_ae (h : μ ≤ ν) (f : Lp ℝ 2 ν) : restrict h f =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

theorem restrict_norm (h : μ ≤ ν) (f : Lp ℝ 2 ν) : ‖restrict h f‖ ≤ ‖f‖ := by
  rw [restrict, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure f h)

theorem restrict_sub (h : μ ≤ ν) (f g : Lp ℝ 2 ν) :
    restrict h (f - g) = restrict h f - restrict h g := by
  apply Lp.ext
  filter_upwards [restrict_ae h (f - g), (ae_mono h) (Lp.coeFn_sub f g),
    Lp.coeFn_sub (restrict h f) (restrict h g), restrict_ae h f, restrict_ae h g]
    with t h1 h2 h3 h4 h5
  simp only [h1, h2, h3, Pi.sub_apply, h4, h5]

theorem restrict_continuous (h : μ ≤ ν) : Continuous (restrict h) := by
  have hl : LipschitzWith 1 (restrict h) := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← restrict_sub]
    exact restrict_norm h _
  exact hl.continuous

theorem restrict_toLp (h : μ ≤ ν) {f : I → ℝ} (hf : MemLp f 2 ν)
    (hf' : MemLp f 2 μ) : restrict h (hf.toLp f) = hf'.toLp f :=
  Lp.ext (((restrict_ae h _).trans ((ae_mono h) hf.coeFn_toLp)).trans hf'.coeFn_toLp.symm)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem restrict_continuousMap (h : μ ≤ ν) (f : C(I, ℝ)) :
    restrict h (ContinuousMap.toLp 2 ν ℝ f) = ContinuousMap.toLp 2 μ ℝ f := by
  apply Lp.ext
  exact ((restrict_ae h _).trans ((ae_mono h) (f.coeFn_toLp ν))).trans (f.coeFn_toLp μ).symm

/-- The L² class of a characteristic function for a finite measure. -/
def chi (μ : Measure I) [IsFiniteMeasure μ] {s : Set I} (hs : MeasurableSet s) :
    Lp ℝ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)

theorem chi_ae {s : Set I} (hs : MeasurableSet s) :
    chi μ hs =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn

theorem restrict_chi (h : μ ≤ ν) {s : Set I} (hs : MeasurableSet s) :
    restrict h (chi ν hs) = chi μ hs :=
  Lp.ext (((restrict_ae h _).trans ((ae_mono h) (chi_ae hs))).trans (chi_ae hs).symm)

theorem chi_inner {s t : Set I} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ⟪chi μ hs, chi μ ht⟫_ℝ = μ.real (s ∩ t) := by
  unfold chi
  rw [L2.inner_indicatorConstLp_indicatorConstLp, Real.inner_apply, smul_eq_mul,
    one_mul, mul_one]

theorem chi_univ (μ : Measure I) [IsFiniteMeasure μ] :
    chi μ MeasurableSet.univ = ContinuousMap.toLp 2 μ ℝ (ContinuousMap.const I 1) := by
  apply Lp.ext
  refine ((chi_ae MeasurableSet.univ).trans ?_).trans
    ((ContinuousMap.const I (1 : ℝ)).coeFn_toLp μ).symm
  exact Filter.Eventually.of_forall fun t => Set.indicator_of_mem (Set.mem_univ t) _

theorem chi_norm (μ : Measure I) [IsFiniteMeasure μ] {s : Set I} (hs : MeasurableSet s) :
    ‖chi μ hs‖ ^ 2 = μ.real s := by
  rw [← real_inner_self_eq_norm_sq, chi_inner, Set.inter_self]

end Kirchhoff.Weights.ScalarL2
