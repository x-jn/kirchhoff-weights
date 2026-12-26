module

public import Damping.DirectSumMultiplier
public import Damping.SpectralModel

@[expose] public section

/-!
# Faithfulness of measurable bands in the disjoint union

The frequency multiplier on a non-null measurable band has a unit vector
supported in the band, even in a nonseparable Hilbert space.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Damping.DirectSum

variable {ι X 𝕜 H : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] {μ : ι → Measure X}
    [∀ i, IsFiniteMeasure (μ i)]

theorem measure_ne_zero_iff_unit_supported (U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (measure μ))
    {B : Set (Σ _ : ι, X)} (hB : MeasurableSet B) :
    measure μ B ≠ 0 ↔ ∃ x : H, ‖x‖ = 1 ∧ ∀ᵐ y ∂measure μ, y ∉ B → U x y = 0 := by
  refine ⟨exists_unit_supported U hB, ?_⟩
  rintro ⟨x, hx, h⟩ hz
  have hB' : ∀ᵐ y ∂measure μ, y ∉ B := by
    rw [MeasureTheory.ae_iff]
    simpa using hz
  have hu : U x = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr <|
    (h.and hB').mono fun _ hy => hy.1 hy.2
  have hx₀ : x = 0 := U.injective (by simpa using hu)
  simp [hx₀] at hx

section Eigenvalue

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    {A : G →ₗ.[𝕜] G} {U : G ≃ₗᵢ[𝕜] Lp 𝕜 2 (measure μ)}
    {ω : (Σ _ : ι, X) → ℝ}

/-- A point of the square-root frequency spectrum gives a genuine
eigenvector precisely when its level set has positive measure. -/
theorem level_iff_eigenvalue (h : Damping.Spectral.Represents A U ω)
    {c : ℝ} (hc : 0 ≤ c) :
    measure μ {y | ω y = c} ≠ 0 ↔
      ∃ x : G, ‖x‖ = 1 ∧ (x, ((c ^ 2 : ℝ) : 𝕜) • x) ∈ A.graph := by
  have hB : MeasurableSet {y | ω y = c} := h.1 (measurableSet_singleton c)
  rw [measure_ne_zero_iff_unit_supported U hB]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [h.2.2, map_smul]
  have hmul : ∀ᵐ y ∂measure μ, (((c ^ 2 : ℝ) : 𝕜) • U x : Lp 𝕜 2 (measure μ)) y =
      c ^ 2 • U x y := by
    filter_upwards [Lp.coeFn_smul ((c ^ 2 : ℝ) : 𝕜) (U x)] with y hy
    exact hy.trans (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _).symm
  constructor
  · intro hs
    filter_upwards [hmul, hs] with y hy hsy
    by_cases he : ω y = c
    · rw [hy, he]
    · rw [hy, hsy he, smul_zero, smul_zero]
  · intro hs
    filter_upwards [hmul, hs] with y hy hsy hne
    have hz : (ω y ^ 2 - c ^ 2) • U x y = 0 := by
      rw [sub_smul, ← hy, hsy, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun he =>
      hne ((sq_eq_sq₀ (h.2.1 y) hc).mp he))

/-- Injectivity of the resolvent excludes its own zero level. The
frequency level zero remains present precisely for a nontrivial kernel
of the original operator. -/
theorem zero_frequency_iff_kernel (h : Damping.Spectral.Represents A U ω) :
    measure μ {y | ω y = 0} ≠ 0 ↔
      ∃ x : G, ‖x‖ = 1 ∧ (x, 0) ∈ A.graph := by
  simpa using level_iff_eigenvalue h (le_refl (0 : ℝ))

end Eigenvalue
end Damping.DirectSum
