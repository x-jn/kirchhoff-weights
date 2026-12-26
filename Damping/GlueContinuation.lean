module

public import Damping.GlueVariation
public import Damping.RegularityStrain

@[expose] public section

/-!
# Finite lifespan forces infinite strain variation

This specializes the abstract continuation estimate to the actual derivative
of the strain in the spectral equation. Neither the total energy identity nor
a positive lower bound on the frequency is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {μ : ℝ}

/-- The lifespan alternative of Lemma 2.2, with an explicit obstruction
both by a left limit and by non-integrability on the half-open interval.
The inputs are exactly uniform local existence and closed uniqueness. -/
theorem maximal_variation (hl : UniformLocal ν ω g m E)
    (hu : UniqueClosed ν ω g m u₀ v₀) (hD : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x) :
    (∃ u v, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v) ∨
    ∃ T : ℝ, 0 < T ∧ ∃ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v ∧
      Tendsto (fun t => ∫ z in (0:ℝ)..t, |strainRate ν ω (u z) (v z)|) (𝓝[<] T) atTop ∧
      ¬ IntegrableOn (fun z => |strainRate ν ω (u z) (v z)|) (Ico 0 T) ∧
      (∀ b ∈ closedTimes ν ω g m u₀ v₀, b < T) := by
  rcases maximal_alternative hl hu hD with h | ⟨T, hT, u, v, hs, hdiv, hmax⟩
  · exact Or.inl h
  have hvar := hs.variation_tendsto_of_density_tendsto hD hω hg hm hμ hmμ
    (hs.continuousOn_strainRate hω hmω)
    (fun _ ht => hs.hasDerivWithinAt_strain ordConnected_Ico hω hmω ht) hdiv
  exact Or.inr ⟨T, hT, u, v, hs, hvar, not_integrableOn_of_variation_tendsto hT hvar, hmax⟩

/-- For global existence it suffices to bound total variation close to
each possible finite endpoint. The bound may depend on the solution. -/
theorem global_of_variation_bound (hl : UniformLocal ν ω g m E)
    (hu : UniqueClosed ν ω g m u₀ v₀) (hD : InDomain ν ω u₀ v₀)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hbound : ∀ T : ℝ, 0 < T → ∀ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v →
      ∃ M : ℝ, ∀ᶠ t in 𝓝[<] T, (∫ z in (0:ℝ)..t, |strainRate ν ω (u z) (v z)|) ≤ M) :
    ∃ u v, IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v := by
  rcases maximal_variation hl hu hD hmω hω hg hm hμ hmμ with h | ⟨T, hT, u, v, hs, hdiv, _⟩
  · exact h
  obtain ⟨M, hM⟩ := hbound T hT u v hs
  obtain ⟨_, ht, hgt⟩ := (hM.and (hdiv.eventually (eventually_gt_atTop M))).exists
  exact False.elim (hgt.not_ge ht)

end Damping.Local

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {μ T : ℝ}

/-- The strain variation is an extended nonnegative integral over the
actual time interval, even if the scalar derivative is not integrable. -/
theorem IsSolution.finite_variation_iff
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    IntegrableOn (fun z => |strainRate ν ω (u z) (v z)|) (Ico 0 T) ↔
      (∫⁻ z in Ico 0 T, ENNReal.ofReal |strainRate ν ω (u z) (v z)|) < ⊤ := by
  have hm := (hs.continuousOn_strainRate hω hmω).abs.aestronglyMeasurable
    (μ := volume) measurableSet_Ico
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ico 0 T)]
      (fun z => |strainRate ν ω (u z) (v z)|) :=
    ae_of_all _ fun _ => abs_nonneg _
  rw [lt_top_iff_ne_top]
  exact (lintegral_ofReal_ne_top_iff_integrable hm hn).symm

/-- A finite amount of strain variation ensures closed existence past
the given endpoint. This part requires no uniqueness assumption. -/
theorem UniformLocal.reach_past_of_finite_variation
    (hl : UniformLocal ν ω g m E) (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hg : ∀ y, 0 ≤ g y) (hm : LocallyLipschitzOn (Ici 0) m)
    (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hfinite : IntegrableOn (fun z => |strainRate ν ω (u z) (v z)|) (Ico 0 T)) :
    ∃ b ∈ closedTimes ν ω g m u₀ v₀, T < b := by
  by_contra hne
  have hmax : ∀ b ∈ closedTimes ν ω g m u₀ v₀, b < T := by
    intro b hb
    obtain ⟨d, hd, hbd⟩ := hl.longer_time hb
    exact hbd.trans_le (le_of_not_gt fun h => hne ⟨d, hd, h⟩)
  have hT := hs.start.2
  have hvar := hs.variation_tendsto_of_density_tendsto hD hω hg hm hμ hmμ
    (hs.continuousOn_strainRate hω hmω)
    (fun _ ht => hs.hasDerivWithinAt_strain ordConnected_Ico hω hmω ht)
    (hl.tendsto_density hT hs hmax)
  exact not_integrableOn_of_variation_tendsto hT hvar hfinite

end Damping.Local
