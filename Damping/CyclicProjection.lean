module

public import Damping.CyclicIntrinsic
public import Damping.DiniMeasureProjection

@[expose] public section

/-!
# Real spectral projections do not depend on the model

Equality of the masses of a Borel set and of its complement identifies
the two kernels and hence the two projections.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Spectral

variable {H Y Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {τ : Measure Z}
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {V : H ≃ₗᵢ[ℝ] Lp ℝ 2 τ} {ω : Y → ℝ} {ξ : Z → ℝ}
  {A : H →ₗ.[ℝ] H}

private theorem projection_compl (hω : Measurable ω) {B : Set ℝ} (hB : MeasurableSet B)
    (x : H) :
    Clusters.projection U ω hω Bᶜ x = x - Clusters.projection U ω hω B x := by
  apply U.injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [Clusters.projection_ae U ω hω hB.compl x, Clusters.projection_ae U ω hω hB x,
    Lp.coeFn_sub (U x) (U (Clusters.projection U ω hω B x))] with y hc hb hs
  rw [hs, Pi.sub_apply, hc, hb]
  by_cases hy : ω y ∈ B <;> simp [hy]

variable [CompleteSpace H]

theorem Represents.clusterMeasure_eq (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    Clusters.spectralMeasure U ω x = Clusters.spectralMeasure V ξ x := by
  rw [← Dini.spectralMeasure_eq_clusters, ← Dini.spectralMeasure_eq_clusters,
    Dini.spectralMeasure_eq_scalarMeasure, Dini.spectralMeasure_eq_scalarMeasure,
    hU.scalarMeasure_eq hV hA h]

private theorem projection_zero_transfer (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {B : Set ℝ} (hB : MeasurableSet B)
    {x : H} (hx : Clusters.projection U ω hU.1 B x = 0) :
    Clusters.projection V ξ hV.1 B x = 0 := by
  have hm := congrArg (fun μ : Measure ℝ => (μ B).toReal) (hU.clusterMeasure_eq hV hA h x)
  rw [Clusters.spectralMeasure_apply U ω hU.1 hB,
    Clusters.spectralMeasure_apply V ξ hV.1 hB, hx,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hm
  simpa using hm.symm

theorem Represents.clusterProjection_eq (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (B : Set ℝ) :
    Clusters.projection U ω hU.1 B = Clusters.projection V ξ hV.1 B := by
  by_cases hB : MeasurableSet B
  · ext x
    let p := Clusters.projection U ω hU.1 B x
    have hfix : Clusters.projection U ω hU.1 B p = p :=
      Clusters.projection_idem U ω hU.1 B hB x
    have h₁ : Clusters.projection U ω hU.1 Bᶜ p = 0 := by
      rw [projection_compl hU.1 hB, hfix, sub_self]
    have h₂ : Clusters.projection U ω hU.1 B (x - p) = 0 := by
      rw [map_sub, hfix]
      exact sub_self _
    have h₃ := projection_zero_transfer hU hV hA h hB.compl h₁
    have h₄ := projection_zero_transfer hU hV hA h hB h₂
    rw [projection_compl hV.1 hB, sub_eq_zero] at h₃
    rw [map_sub, sub_eq_zero] at h₄
    exact h₃.trans h₄.symm
  · simp only [Clusters.projection, dite_eq_right hB]

/-- In particular membership in the high-frequency subspace can be
tested on a single intrinsic scalar measure. -/
theorem Represents.clusterFixed_iff (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {B : Set ℝ}
    (hB : MeasurableSet B) (x : H) :
    Clusters.projection U ω hU.1 B x = x ↔
      ∀ᵐ t ∂intrinsicMeasure hA h x, t ∈ B := by
  rw [hU.intrinsicMeasure_eq hA h x, scalarMeasure_eq_dini, Dini.spectralMeasure_eq_clusters]
  refine ⟨Clusters.spectralMeasure_support U ω hU.1 hB, ?_⟩
  intro hx
  have hz : Clusters.spectralMeasure U ω x Bᶜ = 0 := ae_iff.mp hx
  rw [Clusters.spectralMeasure_apply U ω hU.1 hB.compl, projection_compl hU.1 hB] at hz
  have he := congrArg ENNReal.toReal hz
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))).symm

end Damping.Spectral
