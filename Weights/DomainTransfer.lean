module

public import Weights.DomainModel
public import Weights.DomainCyclic

@[expose] public section

/-!
# The cyclic model inside any multiplication representation

Polynomial approximations in the scalar L² space and a common subsequence
identify the cyclic embedding pointwise, even when the ambient measure
space is neither finite nor separable.
-/

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory Damping Polynomial Filter Topology
open scoped InnerProductSpace unitInterval ENNReal Polynomial

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Y] {ν : Measure Y}
variable {A : E →ₗ.[ℝ] E} {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

theorem scalar_ae_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (x : E) {p : I → Prop}
    (hp : ∀ᵐ t ∂(shiftedInverse_unit hA hn).scalarMeasure x, p t) :
    ∀ᵐ y ∂ν, U x y ≠ 0 → p (Spectral.compactFrequency (ω y)) := by
  rw [compactMeasure_eq_model hA hn hU x] at hp
  have h1 := ae_of_ae_map Spectral.compactFrequency_continuous.measurable.aemeasurable hp
  rw [Spectral.scalarMeasure] at h1
  have h2 := ae_of_ae_map hU.1.aemeasurable h1
  have hd : AEMeasurable (fun y => ENNReal.ofReal (‖U x y‖ ^ 2)) ν :=
    (((Lp.aestronglyMeasurable (U x)).norm.aemeasurable).pow_const 2).ennreal_ofReal
  filter_upwards [(ae_withDensity_iff' hd).mp h2] with y hy hxy
  exact hy (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hxy))).ne'

theorem polynomial_ae_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (x : E) (p : ℝ[X]) :
    ∀ᵐ y ∂ν, U (aeval (shiftedInverse hA hn) p x) y =
      p.eval (Spectral.compactFrequency (ω y) : ℝ) • U x y := by
  let R := shiftedInverse hA hn
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, ContinuousLinearMap.algebraMap_apply, map_smul]
    filter_upwards [Lp.coeFn_smul a (U x)] with y hy
    rw [hy, Pi.smul_apply, eval_C]
  | add p q hp hq =>
    rw [map_add]
    change ∀ᵐ y ∂ν, U (aeval R p x + aeval R q x) y = _
    rw [map_add]
    filter_upwards [hp, hq, Lp.coeFn_add (U (aeval R p x)) (U (aeval R q x))] with y h1 h2 h3
    dsimp only [R] at h3 ⊢
    rw [h3, Pi.add_apply, h1, h2, eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X]
    let q := C a * X ^ n
    have he := hU.resolvent_ae hA (Spectral.nonnegative_iff.mpr hn) (aeval R q x)
    rw [← shiftedInverse_eq_resolvent hA hn] at he
    change ∀ᵐ y ∂ν, U (R (aeval R q x)) y = _
    filter_upwards [ih, he] with y h1 h2
    dsimp only [R, q] at h2 ⊢
    simp only [h2, h1, smul_smul, eval_mul, eval_X]

theorem denseRange_polyL2 (μ : Measure I) [IsFiniteMeasure μ] :
    DenseRange (fun p : ℝ[X] =>
      ContinuousMap.toLp 2 μ ℝ (IsUnitOperator.restrictPoly p)) := by
  have hd : DenseRange IsUnitOperator.restrictPoly := by
    intro f
    rw [show Set.range IsUnitOperator.restrictPoly = (polynomialFunctions I : Set C(I, ℝ)) from
      (polynomialFunctions_coe I).symm]
    exact continuousMap_mem_polynomialFunctions_closure 0 1 f
  have hj := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  exact hj.comp hd (ContinuousMap.toLp 2 μ ℝ).continuous

theorem cyclic_polynomial (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (x : E) (p : ℝ[X]) :
    (shiftedInverse_unit hA hn).cyclic x (ContinuousMap.toLp 2
      ((shiftedInverse_unit hA hn).scalarMeasure x) ℝ (IsUnitOperator.restrictPoly p)) =
      aeval (shiftedInverse hA hn) p x := by
  rw [IsUnitOperator.cyclic_continuous, IsUnitOperator.restrictPoly, IsUnitOperator.calculus_poly]

private theorem polynomial_approx_seq (μ : Measure I) [IsFiniteMeasure μ] (v : Lp ℝ 2 μ) :
    ∃ p : ℕ → ℝ[X], Tendsto (fun n =>
      ContinuousMap.toLp 2 μ ℝ (IsUnitOperator.restrictPoly (p n))) atTop (𝓝 v) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_polyL2 μ v)
  change ∀ n, ∃ p : ℝ[X], ContinuousMap.toLp 2 μ ℝ (IsUnitOperator.restrictPoly p) = u n at hu
  choose p hp using hu
  exact ⟨p, by simp only [hp]; exact ht⟩

/-- Every scalar L² representative is transported by the chosen model.
No positivity of the model measure on open sets is needed. -/
theorem cyclic_ae_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (x : E)
    (v : Lp ℝ 2 ((shiftedInverse_unit hA hn).scalarMeasure x)) {f : I → ℝ}
    (hv : v =ᵐ[(shiftedInverse_unit hA hn).scalarMeasure x] f) :
    ∀ᵐ y ∂ν, U ((shiftedInverse_unit hA hn).cyclic x v) y =
      f (Spectral.compactFrequency (ω y)) • U x y := by
  let μ := (shiftedInverse_unit hA hn).scalarMeasure x
  let K := (shiftedInverse_unit hA hn).cyclic x
  obtain ⟨p, ht⟩ := polynomial_approx_seq μ v
  let u (n : ℕ) := ContinuousMap.toLp 2 μ ℝ (IsUnitOperator.restrictPoly (p n))
  have hu : Tendsto u atTop (𝓝 v) := ht
  have hw : Tendsto (fun n => U (K (u n))) atTop (𝓝 (U (K v))) :=
    (U.continuous.comp K.continuous).continuousAt.tendsto.comp hu
  obtain ⟨a, ha, he⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨b, hb, he'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hw.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hd : ∀ᵐ t ∂μ, ∀ n : ℕ, u n t = (p n).eval (t : ℝ) := by
    apply ae_all_iff.mpr
    intro n
    exact (IsUnitOperator.restrictPoly (p n)).coeFn_toLp (p := 2) (𝕜 := ℝ) μ
  have hpt : ∀ᵐ t : I ∂μ, Tendsto (fun i => (p (a (b i))).eval (t : ℝ)) atTop (𝓝 (f t)) := by
    filter_upwards [he, hd, hv] with t h1 h2 h3
    have hh : Tendsto (fun i => u (a i) t) atTop (𝓝 (v t)) := h1
    rw [← h3]
    exact (hh.comp hb.tendsto_atTop).congr' (.of_forall fun i => h2 (a (b i)))
  have hr : ∀ᵐ y ∂ν, ∀ n : ℕ, U (K (u n)) y =
      (p n).eval (Spectral.compactFrequency (ω y) : ℝ) • U x y := by
    apply ae_all_iff.mpr
    intro n
    dsimp only [u, K, μ]
    rw [cyclic_polynomial]
    exact polynomial_ae_model hA hn hU x _
  filter_upwards [scalar_ae_model hA hn hU x hpt, he', hr] with y hy h1 h2
  have hh : Tendsto (fun i => U (K (u (a (b i)))) y) atTop (𝓝 (U (K v) y)) := h1
  apply tendsto_nhds_unique hh
  by_cases hx : U x y = 0
  · simpa only [h2, hx, smul_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  · exact ((hy hx).smul (tendsto_const_nhds (x := U x y))).congr'
      (.of_forall fun i => (h2 (a (b i))).symm)

end Kirchhoff.Weights
