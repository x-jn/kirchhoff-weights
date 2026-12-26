module

public import Weights.DomainLaplacian
public import Weights.DomainFrequency
public import Damping.Spectral
public import Damping.SpectralReal
public import Damping.CyclicUniqueness

@[expose] public section

/-!
# Compatibility of the real resolution and the multiplication model

The two inverses are identical by the actual graph. Their scalar measures
then agree by compact moment uniqueness. The Euclidean realizations enter
the common multiplication theorem with no additional spectral assumptions.
-/

noncomputable section

namespace Kirchhoff.Weights

open MeasureTheory Damping
open scoped InnerProductSpace unitInterval

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace Y] {ν : Measure Y}
variable {A : E →ₗ.[ℝ] E} {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

theorem shiftedInverse_eq_resolvent (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    shiftedInverse hA hn = Spectral.resolvent hA (Spectral.nonnegative_iff.mpr hn) := by
  ext x
  have hg := Spectral.resolvent_graph hA (Spectral.nonnegative_iff.mpr hn) x
  rwa [shiftedInverse_graph hA hn, sub_add_cancel] at hg

theorem compactMeasure_eq_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (x : E) :
    (shiftedInverse_unit hA hn).scalarMeasure x =
      (Spectral.scalarMeasure U ω x).map Spectral.compactFrequency := by
  apply Cyclic.eq_of_moments
  intro n
  rw [hU.compact_moment hA (Spectral.nonnegative_iff.mpr hn), ← shiftedInverse_eq_resolvent]
  have he := (shiftedInverse_unit hA hn).integral_scalarMeasure x
    (IsUnitOperator.coordinate ^ n)
  rw [map_pow, IsUnitOperator.calculus_coordinate, real_inner_comm] at he
  exact he

theorem frequencyMeasure_eq_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    (hU : Spectral.Represents A U ω) (x : E) :
    frequencyMeasure hA hn x = Spectral.scalarMeasure U ω x := by
  rw [frequencyMeasure, compactMeasure_eq_model hA hn hU]
  exact hU.recover_scalarMeasure x

theorem exists_real_model (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) :
    ∃ (s : Set E) (μ : s → Measure I), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (V : E ≃ₗᵢ[ℝ] Lp ℝ 2 (Damping.DirectSum.measure μ)) (w : (Σ _ : s, I) → ℝ),
        Spectral.Represents A V w ∧
          ∀ x : E, frequencyMeasure hA hn x = Spectral.scalarMeasure V w x := by
  obtain ⟨s, μ, hf, V, w, hV⟩ := Spectral.exists_representation hA
    (Spectral.nonnegative_iff.mpr hn)
  exact ⟨s, μ, hf, V, w, hV, frequencyMeasure_eq_model hA hn hV⟩

namespace Domains

variable {d : ℕ} {Ω : Set (Space d)}

/-- Dirichlet and variational Neumann operators meet the assumptions
of the common real multiplication theorem on every Euclidean open set. -/
theorem euclidean_model_hypotheses (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) :
    IsSelfAdjoint (laplacian Ω b) ∧ Spectral.Nonnegative (laplacian Ω b) ∧
      RelativelyDense (frequencySpectrum (laplacian Ω b)) :=
  ⟨laplacian_selfAdjoint ho b, Spectral.nonnegative_iff.mpr (laplacian_nonnegative ho b),
    laplacian_relativelyDense hd ho hne b⟩

/-- No compactness or pure point assumption is needed in either realization. -/
theorem euclidean_model (ho : IsOpen Ω) (b : Boundary) :
    ∃ (s : Set (H Ω)) (μ : s → Measure I), (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ (V : H Ω ≃ₗᵢ[ℝ] Lp ℝ 2 (Damping.DirectSum.measure μ)) (w : (Σ _ : s, I) → ℝ),
        Spectral.Represents (laplacian Ω b) V w ∧
          ∀ x : H Ω, frequencyMeasure (laplacian_selfAdjoint ho b)
            (laplacian_nonnegative ho b) x = Spectral.scalarMeasure V w x :=
  exists_real_model (E := H Ω) (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)

end Domains

end Kirchhoff.Weights
