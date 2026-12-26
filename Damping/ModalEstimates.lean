module

public import Damping.Modal
public import Damping.ModalKernel
public import Damping.Energy
public import Damping.GlobalInputs

@[expose] public section

/-!
# Estimates for the global existence argument

All constants are chosen before the spectral point, the times of the
split, and the terminal time of the compact integration interval. The
energy bound also controls the displacement part of the damping integral.
The solution and its energy sublevel determine a single Lipschitz constant
of the Kirchhoff law. No finiteness of the strain variation is assumed.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal

namespace Damping.Modal

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {G μ : ℝ}

/-- The inputs to the frequency split, derived from the spectral evolution. -/
theorem estimates (hs : Local.IsSolution ν ω g m J 0 u₀ v₀ u v)
    (hJ : J.OrdConnected) (hp : J ⊆ Ici 0)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hμm : ∀ s ≥ 0, μ ≤ m s) :
    ∃ K : ℝ≥0, ∃ k : ℝ, ForwardBounds ν ω g m J u₀ v₀ u v K μ k := by
  obtain ⟨B, hB, hbound⟩ :=
    Energy.bounds hs hJ hω hmω hg hmg hG hgG hm.continuousOn hμ hμm
  have hcoeff (t : ℝ) (ht : t ∈ J) : Local.strain ν ω (u t) ≤ B :=
    (hbound t ht (hp ht)).1
  have hg' : ∀ᵐ y ∂ν, 0 ≤ g y ∧ g y ≤ G * (1 + ω y) :=
    Eventually.of_forall fun y => ⟨hg y, hgG y⟩
  obtain ⟨K, hK, hlip, k, hk, hone⟩ :=
    uniform_one_frequency hs hJ hp hμ hG hg' hm hμm hcoeff
      (hs.continuousOn_strainRate hω hmω)
      (fun _ ht => hs.hasDerivWithinAt_strain hJ hω hmω ht)
  refine ⟨K, k, hK, hk, hlip, hone, ?_, ?_, B, hB, ?_⟩
  · intro t ht
    have hd := hs.domain t ht
    exact ⟨Energy.integrable_energy hd hω hmω _,
      Energy.integrable_omega_energy hd hω hmω _,
      (Energy.integrable_genergy hd hmω hg hmg hgG _).integrableOn⟩
  · intro t ht
    exact Energy.strainRate_le (hs.domain t ht) hω hmω hμ
      (hμm _ (Energy.strain_nonneg ν ω (u t))) K.coe_nonneg
  · intro t ht
    exact (hbound t ht (hp ht)).2.2

end Damping.Modal
