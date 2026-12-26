module

public import Damping.SpectralZorn
public import Damping.SpectralFromResolvent
public import Damping.DirectSumMultiplier

@[expose] public section

/-!
# A scalar spectral representation from a Hilbert sum

The measure is a possibly uncountable disjoint sum of finite measures.
The zero multiplier of the resolvent has zero mass by injectivity. The
multiplier one is retained and gives precisely the zero-frequency sector.
-/

noncomputable section

open Set MeasureTheory Filter
namespace Damping.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {A : H →ₗ.[𝕜] H} {R : H →L[𝕜] H}

/-- The frequency on the disjoint union, obtained from the resolvent coordinate. -/
def grid (ι : Type*) (y : Σ _ : ι, UnitInterval) : ℝ := frequency y.2.val

theorem grid_nonneg {ι : Type*} (y : Σ _ : ι, UnitInterval) : 0 ≤ grid ι y :=
  Real.sqrt_nonneg _

/-- Assemble the cyclic models for the resolvent, without assuming a
countable family of generators for the Hilbert space. -/
theorem representation_of_cyclic
    (hR : R.IsPositive) (hinj : Function.Injective R)
    (hgraph : ∀ x z : H, (x, z) ∈ A.graph ↔ R (x + z) = x)
    (hcyc : ∀ h, CyclicFor R h) :
    ∃ (s : Set H) (μ : s → Measure UnitInterval),
      (∀ i, IsFiniteMeasure (μ i)) ∧
      ∃ U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 (DirectSum.measure μ), Represents A U (grid s) := by
  obtain ⟨s, μ, hfin, V, hV⟩ := diagonal_sum hR hcyc
  let _ : ∀ i, IsFiniteMeasure (μ i) := hfin
  let r : s → UnitInterval → ℝ := fun _ t => t.val
  have hr : ∀ i, Measurable (r i) := fun _ => measurable_subtypeVal
  let U := V.trans (DirectSum.equiv 𝕜 μ).symm
  have hm : Measurable (fun y : Σ _ : s, UnitInterval => r y.1 y.2) :=
    DirectSum.measurable_iff.mpr hr
  have hne := DirectSum.ae_ne_zero V R r hV hinj hr
  have hb : ∀ᵐ y ∂DirectSum.measure μ, r y.1 y.2 ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [hne] with y hy
    exact ⟨lt_of_le_of_ne y.2.property.1 (Ne.symm hy), y.2.property.2⟩
  exact ⟨s, μ, hfin, U, from_resolvent hgraph (DirectSum.multiplication V R r hV) hm hb⟩

end Damping.Spectral
