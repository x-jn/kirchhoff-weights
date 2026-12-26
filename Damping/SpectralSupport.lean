module

public import Damping.SpectralReal
public import Damping.ClustersProjection
public import Damping.ClustersSelection

@[expose] public section

/-!
# Spectral windows for arbitrary nonnegative self-adjoint operators

The centre of the window is allowed to lie in the continuous spectrum.
The data chosen in different windows are orthogonal unit vectors, with
probability measures on the entire windows. Both the damping and the
frequency are controlled on each such interval.
-/

noncomputable section
open Set MeasureTheory Filter Kirchhoff.Weights
open scoped InnerProductSpace
namespace Damping.Spectral

open Damping.Clusters

variable {ι H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {A : H →ₗ.[ℝ] H}
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} [CompleteSpace H]

/-- Nonzero frequency support follows from the actual unbounded graph. -/
theorem Represents.projection_ne_zero (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    (c : ℝ) (hc : c ∈ frequencySpectrum A) (r : ℝ) (hr : 0 < r) :
    projection U ω hU.1 (Icc (c-r) (c+r)) ≠ 0 := by
  obtain ⟨x,hx⟩ := hU.window_nontrivial hA hc hr
  intro he
  apply hx
  filter_upwards [projection_on_interval U ω hU.1 (c-r) (c+r) x,
    Lp.coeFn_zero ℝ 2 ν] with y hy hz hmem
  rw [← hy hmem, he]
  change U 0 y = 0
  rw [map_zero]
  exact hz

/-- The same frequency centre is used in the coefficient, the damping
and the projection. Nothing requires it to be an eigenvalue. -/
theorem Represents.projected_clusters (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    {γ : ℝ → ℝ} {θ : ℝ}
    (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hm : MonotoneOn γ (Ici 1)) (hθ : θ ≤ 1)
    (hr : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    {C L : ℝ} (hrel : ∀ t ≥ L, ∃ c ∈ frequencySpectrum A, |c-t| ≤ C)
    (p b : ι → ℝ) (hp : ∀ i, L ≤ p i) (hp' : ∀ i, C + 2 ≤ p i)
    (hsep : ∀ i j, i ≠ j → 2*C + 2 < |p i - p j|)
    (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ 1) :
    ∃ (c : ι → ℝ) (g : ι → H),
      (∀ i, c i ∈ frequencySpectrum A ∧ |c i - p i| ≤ C ∧ c i ∈ band γ (b i) (c i) ∧
        band γ (b i) (c i) ⊆ Ici 1 ∧
        (∀ x ∈ band γ (b i) (c i), ∀ y ∈ band γ (b i) (c i),
          |x-y| ≤ b i ∧ |γ x - γ y| ≤ b i) ∧
        ‖g i‖ = 1 ∧ projection U ω hU.1 (band γ (b i) (c i)) (g i) = g i ∧
        IsProbabilityMeasure (spectralMeasure U ω (g i)) ∧
        ∀ᵐ t ∂spectralMeasure U ω (g i), t ∈ band γ (b i) (c i)) ∧
      Pairwise (fun i j => Disjoint (band γ (b i) (c i)) (band γ (b j) (c j))) ∧
      Pairwise (fun i j => ⟪g i, g j⟫_ℝ = 0) := by
  obtain ⟨c, g, hall, hd⟩ := Clusters.projected_clusters (frequencySpectrum A)
    (projection U ω hU.1) (hU.projection_ne_zero hA) (projection_idem U ω hU.1)
    hγ hm hθ hr hrel p b hp hp' hsep hb hb'
  have hproj i := (hall i).2.2.2.2.2.2
  have hmeas (i : ι) : MeasurableSet (band γ (b i) (c i)) := measurableSet_Icc
  refine ⟨c, g, ?_, hd, ?_⟩
  · intro i
    obtain ⟨hc, hcp, hbnd, hsub, hdiam, hg, hPg⟩ := hall i
    exact ⟨hc, hcp, hbnd, hsub, hdiam, hg, hPg, spectralMeasure_probability U ω hU.1 hg,
      spectralMeasure_support U ω hU.1 (hmeas i) hPg⟩
  · intro i j hij
    exact orthogonal_of_disjoint U ω hU.1 (hmeas i) (hmeas j) (hd hij) (hproj i) (hproj j)

end Damping.Spectral
