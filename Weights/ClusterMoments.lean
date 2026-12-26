module

public import Weights.ClusterOscillator
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Scalar moments of the cluster deviations

The spectral measures can be arbitrary Borel probability measures on
compact sets. No atom at the central frequency is required.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]

/-- Reading one linear coordinate of a pair, as a map on the entire
continuous function space. -/
def coordinate (A : Pair →L[ℝ] ℝ) : C(Ω, Pair) →L[ℝ] C(Ω, ℝ) :=
  let L : C(Ω, Pair) →ₗ[ℝ] C(Ω, ℝ) := {
    toFun := fun h => ⟨fun ω => A (h ω), A.continuous.comp h.continuous⟩
    map_add' := fun f g => ContinuousMap.ext fun ω => A.map_add (f ω) (g ω)
    map_smul' := fun t f => ContinuousMap.ext fun ω => A.map_smul t (f ω) }
  L.mkContinuous ‖A‖ (fun f =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg f))).mpr
      (fun ω => (A.le_opNorm (f ω)).trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm ω) (norm_nonneg _))))

theorem coordinate_apply (A : Pair →L[ℝ] ℝ) (h : C(Ω, Pair)) (ω : Ω) :
    coordinate A h ω = A (h ω) := rfl

def first : C(Ω, Pair) →L[ℝ] C(Ω, ℝ) := coordinate (ContinuousLinearMap.fst ℝ ℝ ℝ)
def second : C(Ω, Pair) →L[ℝ] C(Ω, ℝ) := coordinate (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem first_norm (h : C(Ω, Pair)) : ‖first h‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg h)).mpr
    fun ω => (norm_fst_le (h ω)).trans (h.norm_coe_le_norm ω)

theorem second_norm (h : C(Ω, Pair)) : ‖second h‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg h)).mpr
    fun ω => (norm_snd_le (h ω)).trans (h.norm_coe_le_norm ω)

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem integrable_curve (f : C(Ω,ℝ)) : Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Averaging is a continuous linear functional of norm at most one. -/
def average : C(Ω,ℝ) →L[ℝ] ℝ :=
  let L : C(Ω,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ ω, f ω ∂ν
    map_add' := fun f g => integral_add (integrable_curve ν f) (integrable_curve ν g)
    map_smul' := fun t f => integral_const_mul t f }
  L.mkContinuous 1 (fun f => by
    change ‖∫ ω, f ω ∂ν‖ ≤ _
    simpa using norm_integral_le_of_norm_le_const
      (μ := ν) (f := f) (Filter.Eventually.of_forall f.norm_coe_le_norm))

theorem average_apply (f : C(Ω,ℝ)) : average ν f = ∫ ω, f ω ∂ν := rfl

theorem average_bound (f : C(Ω,ℝ)) : |average ν f| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs, average_apply]
  simpa using norm_integral_le_of_norm_le_const
    (μ := ν) (f := f) (Filter.Eventually.of_forall f.norm_coe_le_norm)

theorem average_sub_bound (f g : C(Ω,ℝ)) : |average ν f - average ν g| ≤ ‖f-g‖ := by
  rw [← map_sub]
  exact average_bound ν _

/-- The second moment around a specified central scalar. -/
def moment (s : ℝ) (f : C(Ω, ℝ)) : ℝ :=
  s^2 + 2*s*average ν f + average ν (f*f)

theorem moment_integral (s : ℝ) (f : C(Ω, ℝ)) :
    moment ν s f = ∫ ω, (s + f ω)^2 ∂ν := by
  let g := ContinuousMap.const Ω (s^2) + (2*s) • f + f*f
  have hg : ∀ ω, g ω = (s + f ω)^2 := by
    intro ω
    change s^2 + (2*s)*f ω + f ω * f ω = _
    ring
  have hconst : average ν (ContinuousMap.const Ω (s^2)) = s^2 := by
    change (∫ _ : Ω, s^2 ∂ν) = _
    simp
  calc
    _ = average ν g := by
      unfold g moment
      rw [map_add, map_add, map_smul, smul_eq_mul, hconst]
    _ = _ := by rw [average_apply]; simp_rw [hg]

theorem moment_nonneg (s : ℝ) (f : C(Ω, ℝ)) : 0 ≤ moment ν s f := by
  rw [moment_integral]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem moment_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : X → ℝ} {f : X → C(Ω, ℝ)} {n : WithTop ℕ∞}
    (hs : ContDiff ℝ n s) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => moment ν (s x) (f x)) := by
  have h : ContDiff ℝ n (average ν) := (average ν).contDiff
  exact ((hs.pow 2).add ((contDiff_const.mul hs).mul (h.comp hf))).add
    (h.comp (hf.mul hf))

/-- In a difference of corrections, the central scalar displacement
is multiplied by the sup norm of a deviation. This is also the term
needed for an active central coordinate. -/
theorem moment_correction (s t : ℝ) (f g : C(Ω, ℝ)) :
    |(moment ν s f - s^2) - (moment ν t g - t^2)| ≤
      2*‖f‖*|s-t| + (2*|t| + ‖f‖ + ‖g‖)*‖f-g‖ := by
  have h : (moment ν s f - s^2) - (moment ν t g - t^2) =
      (2*(s-t)*average ν f + 2*t*average ν (f-g)) + average ν ((f+g)*(f-g)) := by
    rw [show (f+g)*(f-g) = f*f - g*g by ring, map_sub, map_sub]
    unfold moment
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h1 : |2*(s-t)*average ν f + 2*t*average ν (f-g)| ≤
      2*|s-t| * ‖f‖ + 2*|t| * ‖f-g‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (average_bound ν f) (by positivity))
      (mul_le_mul_of_nonneg_left (average_bound ν (f-g)) (by positivity))
  refine (add_le_add h1 (average_bound ν ((f+g)*(f-g)))).trans ?_
  have hh := (norm_mul_le (f+g) (f-g)).trans
    (mul_le_mul_of_nonneg_right (norm_add_le f g) (norm_nonneg _))
  linarith

end Kirchhoff.Weights.Cluster
