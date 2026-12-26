module

public import Damping.CyclicMoments
public import Damping.CyclicMeasure
public import Damping.SpectralFromResolvent
public import Damping.SpectralResolvent

@[expose] public section

/-!
# Uniqueness of the scalar spectral measure

The moments of the bounded resolvent are intrinsic. Compact moment
uniqueness then gives the frequency measure, since the resolvent symbol
has a Borel inverse on the nonnegative half-line. The two representations
may use unrelated measure spaces, even in different universes.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped unitInterval

namespace Damping.Spectral

/-- The resolvent symbol, with codomain the compact unit interval. -/
def compactFrequency (q : ℝ) : I :=
  ⟨(1 + q^2)⁻¹, inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg q)),
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg q))⟩

theorem compactFrequency_continuous : Continuous compactFrequency := by
  have h : Continuous (fun q : ℝ => (1 + q^2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun q =>
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg q)).ne'
  exact h.subtype_mk _

theorem frequency_compactFrequency {q : ℝ} (hq : 0 ≤ q) :
    frequency (compactFrequency q) = q := by
  change Real.sqrt (((1 + q^2)⁻¹)⁻¹ - 1) = q
  rw [inv_inv, add_sub_cancel_left, Real.sqrt_sq hq]

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {τ : Measure Z}
  {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 τ} {ω : Y → ℝ} {ξ : Z → ℝ}
  {A : H →ₗ.[𝕜] H}

theorem Represents.recover_scalarMeasure (hU : Represents A U ω) (x : H) :
    ((scalarMeasure U ω x).map compactFrequency).map (fun t : I => frequency t) =
      scalarMeasure U ω x := by
  have hf : Measurable (fun t : I => frequency t) :=
    (continuous_subtypeVal.measurable.inv.sub measurable_const).sqrt
  rw [scalarMeasure, Measure.map_map hf compactFrequency_continuous.measurable,
    Measure.map_map (hf.comp compactFrequency_continuous.measurable) hU.1]
  congr 1
  funext y
  exact frequency_compactFrequency (hU.2.1 y)

variable [CompleteSpace H]

theorem Represents.resolvent_ae (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    ∀ᵐ y ∂ν, U (resolvent hA h x) y = (compactFrequency (ω y) : ℝ) • U x y := by
  have hz := (hU.2.2 _ _).mp (resolvent_graph hA h x)
  rw [map_sub] at hz
  filter_upwards [hz, Lp.coeFn_sub (U x) (U (resolvent hA h x))] with y hy hs
  rw [hs] at hy
  have he : U x y = (1 + ω y ^ 2) • U (resolvent hA h x) y := by
    rw [add_smul, one_smul]
    exact sub_eq_iff_eq_add'.mp hy
  change _ = (1 + ω y ^ 2)⁻¹ • U x y
  rw [he, inv_smul_smul₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne']

theorem Represents.resolvent_pow_ae (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) (n : ℕ) :
    ∀ᵐ y ∂ν, U ((resolvent hA h ^ n) x) y =
      (compactFrequency (ω y) : ℝ)^n • U x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [ih, hU.resolvent_ae hA h ((resolvent hA h ^ n) x)] with y hy hz
    rw [hz, hy, smul_smul, pow_succ']

theorem Represents.compact_moment (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) (n : ℕ) :
    (∫ t : I, (t : ℝ)^n ∂(scalarMeasure U ω x).map compactFrequency) =
      RCLike.re (inner 𝕜 x ((resolvent hA h ^ n) x)) := by
  rw [integral_map (f := fun t : I => (t : ℝ)^n)
      compactFrequency_continuous.measurable.aemeasurable
      (continuous_subtypeVal.pow n).aestronglyMeasurable,
    scalarMeasure_integral U ω x hU.1 (F := fun t => (compactFrequency t : ℝ)^n)
      ((continuous_subtypeVal.comp compactFrequency_continuous).pow n).measurable,
    ← U.inner_map_map, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := 𝕜) (U x) (U ((resolvent hA h ^ n) x)))]
  apply integral_congr_ae
  filter_upwards [hU.resolvent_pow_ae hA h x n] with y hy
  change ‖U x y‖ ^ 2 * (compactFrequency (ω y) : ℝ)^n =
    RCLike.re (inner 𝕜 (U x y) (U ((resolvent hA h ^ n) x) y))
  rw [hy, RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_right,
    RCLike.smul_re, inner_self_eq_norm_sq, mul_comm]

/-- All multiplication representations of the same nonnegative self-adjoint
operator give the same finite scalar measure for each vector. -/
theorem Represents.scalarMeasure_eq (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    scalarMeasure U ω x = scalarMeasure V ξ x := by
  have he : (scalarMeasure U ω x).map compactFrequency =
      (scalarMeasure V ξ x).map compactFrequency := by
    apply Cyclic.eq_of_moments
    intro n
    rw [hU.compact_moment hA h, hV.compact_moment hA h]
  rw [← hU.recover_scalarMeasure x, ← hV.recover_scalarMeasure x, he]

end Damping.Spectral
