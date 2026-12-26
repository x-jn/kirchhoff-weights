module

public import Damping.DiniMeasure
public import Damping.CyclicMeasure
public import Damping.ClustersProjection

@[expose] public section

/-!
# The spectral measures used on the two sides of the threshold

A Borel set acts by cutting the transform down to its preimage. This
determines a unique vector in the original Hilbert space and the mass
is its squared norm. In a real representation this action agrees with
the projection used in the construction of localized vectors.
-/

open Set MeasureTheory Filter

namespace Damping.Dini

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}

section Scalar

variable [InnerProductSpace 𝕜 H] (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν) (x : H)

theorem spectralMeasure_eq_scalarMeasure :
    spectralMeasure ν ω (U x) = Spectral.scalarMeasure U ω x := rfl

/-- The projected vector exists in the given representation, even for an
arbitrary control measure. Its squared norm gives the scalar measure. -/
theorem spectralMeasure_existsUnique_projection (hω : Measurable ω)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∃! z : H, (⇑(U z) =ᵐ[ν] (ω ⁻¹' s).indicator (U x)) ∧
      spectralMeasure ν ω (U x) s = ENNReal.ofReal (‖z‖ ^ 2) := by
  let h := (Lp.memLp (U x)).indicator (hω hs).nullMeasurableSet
  let z := U.symm (h.toLp _)
  have hz : ⇑(U z) =ᵐ[ν] (ω ⁻¹' s).indicator (U x) := by
    dsimp only [z]
    rw [U.apply_symm_apply]
    exact MemLp.coeFn_toLp _
  refine ⟨z, ⟨hz, ?_⟩, fun w hw => U.injective (Lp.ext (hw.1.trans hz.symm))⟩
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (U x))).mp (Lp.memLp _)
  have he : ‖U z‖ ^ 2 = ∫ y, ‖U z y‖ ^ 2 ∂ν := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := 𝕜) (U z) (U z))]
    exact integral_congr_ae (Eventually.of_forall fun _ => inner_self_eq_norm_sq _)
  rw [spectralMeasure_projection hω hi hs, ← U.norm_map z, he, ← integral_indicator (hω hs)]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  by_cases hy' : ω y ∈ s <;> simp [hy, hy']

end Scalar

section Real

variable [InnerProductSpace ℝ H] (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (x : H)

/-- Agreement with the scalar measure of the real spectral packets. -/
theorem spectralMeasure_eq_clusters :
    spectralMeasure ν ω (U x) = Clusters.spectralMeasure U ω x := by
  simp only [spectralMeasure, Clusters.spectralMeasure, Real.norm_eq_abs, sq_abs]

theorem spectralMeasure_eq_projection (hω : Measurable ω) {s : Set ℝ} (hs : MeasurableSet s) :
    spectralMeasure ν ω (U x) s = ENNReal.ofReal (‖Clusters.projection U ω hω s x‖ ^ 2) := by
  rw [spectralMeasure_eq_clusters, Clusters.spectralMeasure_apply U ω hω hs x]

end Real

end Damping.Dini
