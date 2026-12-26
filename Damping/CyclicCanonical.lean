module

public import Damping.Cyclic
public import Damping.CyclicMoments

@[expose] public section

/-!
# The compact scalar measure is intrinsic to the cyclic pair

Only the operator and its vector enter the moments. In particular the
finite compression basis, the limiting filter and the isometry used to
construct the cyclic model have no influence on the resulting measure.
-/

noncomputable section
open Set Polynomial MeasureTheory
open scoped unitInterval

namespace Damping.Cyclic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {R : H →L[𝕜] H} {x : H} {μ : Measure I}

theorem orbit_X_pow (R : H →L[𝕜] H) (x : H) (n : ℕ) :
    orbit R x (X ^ n) = (R ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', orbit_X_mul, ih, pow_succ', mul_apply_eq_comp]

theorem model_moment [IsFiniteMeasure μ] {U : Lp 𝕜 2 μ →ₗᵢ[𝕜] H}
    (hU : ∀ p, U (polyLp 𝕜 μ p) = orbit R x p) (n : ℕ) :
    (∫ t : I, (t : ℝ)^n ∂μ) = RCLike.re (inner 𝕜 x ((R ^ n) x)) := by
  have hi : inner 𝕜 x ((R ^ n) x) = inner 𝕜 (polyLp 𝕜 μ 1) (polyLp 𝕜 μ (X ^ n)) := by
    rw [← U.inner_map_map, hU, hU, orbit_one, orbit_X_pow]
  rw [hi, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := 𝕜)
    (polyLp 𝕜 μ 1) (polyLp 𝕜 μ (X ^ n)))]
  apply integral_congr_ae
  filter_upwards [polyLp_ae 𝕜 μ 1, polyLp_ae 𝕜 μ (X ^ n)] with t ht₁ htn
  change (t : ℝ)^n = RCLike.re (inner 𝕜 (polyLp 𝕜 μ 1 t) (polyLp 𝕜 μ (X ^ n) t))
  rw [ht₁, htn, eval_one, eval_pow, eval_X, RCLike.inner_apply, map_one, mul_one,
    RCLike.re_ofReal_pow]

variable [CompleteSpace H] (hR : R.IsPositive) (hc : ‖R‖ ≤ 1)

include hR hc in
theorem existsUnique_moments (x : H) :
    ∃! μ : Measure I, IsFiniteMeasure μ ∧
      ∀ n : ℕ, (∫ t : I, (t : ℝ)^n ∂μ) = RCLike.re (inner 𝕜 x ((R ^ n) x)) := by
  obtain ⟨μ, hfin, _, U, hU⟩ := exists_isometry x hR hc
  refine ⟨μ, ⟨hfin, model_moment hU⟩, ?_⟩
  rintro ν ⟨hν, hνm⟩
  exact eq_of_moments fun n => (hνm n).trans (model_moment hU n).symm

/-- The unique scalar measure of a bounded positive contraction at x. -/
def compactMeasure (x : H) : Measure I :=
  (existsUnique_moments hR hc x).choose

instance compactMeasure_finite (x : H) : IsFiniteMeasure (compactMeasure hR hc x) :=
  (existsUnique_moments hR hc x).choose_spec.1.1

theorem compactMeasure_moment (x : H) (n : ℕ) :
    (∫ t : I, (t : ℝ)^n ∂compactMeasure hR hc x) =
      RCLike.re (inner 𝕜 x ((R ^ n) x)) :=
  (existsUnique_moments hR hc x).choose_spec.1.2 n

theorem compactMeasure_unique [IsFiniteMeasure μ]
    (hμ : ∀ n : ℕ, (∫ t : I, (t : ℝ)^n ∂μ) =
      RCLike.re (inner 𝕜 x ((R ^ n) x))) :
    μ = compactMeasure hR hc x :=
  eq_of_moments fun n => (hμ n).trans (compactMeasure_moment hR hc x n).symm

end Damping.Cyclic
