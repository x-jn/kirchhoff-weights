module

public import Damping.Local
public import Damping.LocalDualMotion
public import Damping.LocalFlowContinuity
public import Damping.Uniqueness

@[expose] public section

/-!
# Local spectral existence for a Borel damping profile

The lifespan is uniform on balls measured by the differentiated
components. Jointly measurable representatives solve the modal equations
outside a fixed spectral null set and give a continuous graph-space
evolution satisfying the dual acceleration equation.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Damping.Local

/-- The length of the initial interval is chosen before the measure,
the spectrum, the damping profile and the data. The profile is Borel on
the nonnegative half-line only. It need not be continuous or monotone,
and it can be positive at the zero frequency. -/
theorem uniform_borel_interval.{y,e} {m : ℝ → ℝ} {μ B : ℝ}
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hB : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (Y : Type y) [MeasurableSpace Y] (ν : Measure Y) (E : Type e)
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (ω : Y → ℝ) (hω : ∀ y, 0 ≤ ω y), Measurable ω →
        ∀ (γ : Ici (0 : ℝ) → ℝ) (G : ℝ), Measurable γ → (∀ r, 0 ≤ γ r) →
          (∀ r, γ r ≤ G * (1 + (r : ℝ))) →
        ∀ (a : ℝ) (u₀ v₀ : Y → E), InDomain ν ω u₀ v₀ →
          (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B →
          let g := fun y => γ ⟨ω y, hω y⟩
          let J := Icc a (a + δ)
          ∃ u v : ℝ → Y → E, IsSolution ν ω g m J a u₀ v₀ u v ∧
            IsGraphSolution ν ω g m J a u₀ v₀ u v ∧
            StronglyMeasurable (fun ty : J × Y => (u ty.1 ty.2, v ty.1 ty.2)) ∧
            (∀ y, ContinuousOn (fun t => (u t y, v t y)) J) := by
  obtain ⟨δ, hδ, H⟩ := uniform_interval.{y,e} hm hμ hmμ hB
  refine ⟨δ, hδ, ?_⟩
  intro Y _ ν E _ _ _ ω hω hmω γ G hmγ hγ hG a u₀ v₀ h₀ hdata g J
  have hmg : Measurable g := hmγ.comp hmω.subtype_mk
  have hg (y) : 0 ≤ g y := hγ _
  have hgrowth (y) : g y ≤ G * (1 + ω y) := hG ⟨ω y, hω y⟩
  obtain ⟨w, z, hw⟩ := H Y ν E ω g hmω hmg hω hg a u₀ v₀ h₀ hdata
  obtain ⟨u, v, hu, _, hmeas, hcont⟩ := hw.measurable_realization
  exact ⟨u, v, hu, hu.graph ordConnected_Icc hω hmω hg hmg hgrowth hm.continuousOn,
    hmeas, hcont⟩

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- The displacement derivative takes values in the velocity graph
space with the exact graph norm. No growth bound on damping is needed. -/
theorem IsSolution.quarter_derivative (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    ∃ U V : ℝ → Lp E 2 ν, ContinuousOn U J ∧ ContinuousOn V J ∧
      ∀ t ∈ J, Quarter.Primal ω (u t) (U t) ∧ Quarter.Primal ω (v t) (V t) ∧
        HasDerivWithinAt U (V t) J t := by
  let p := fun y => Real.sqrt (1 + ω y)
  have hp : Measurable p := (measurable_const.add hmω :
    Measurable (fun y => 1 + ω y)).sqrt
  have hb (y : Y) : p y ^ 2 ≤ 1 + ω y :=
    (Real.sq_sqrt (add_nonneg zero_le_one (hω y))).le
  obtain ⟨U, V, he, hc, hc', hd⟩ := h.displacement_derivative_weighted hJ hω hmω hp hb
  exact ⟨U, V, hc, hc', fun t ht => ⟨(he t ht).1, (he t ht).2, hd t ht⟩⟩

/-- Solutions in the graph class are unique as Hilbert-space curves.
Only representatives solving the modal equations are asserted to agree
outside a common spectral null set for all times. -/
theorem IsGraphSolution.unique [CompleteSpace E] {K : Set ℝ} {p q : Y → E} {w z : ℝ → Y → E}
    (hu : IsGraphSolution ν ω g m J a u₀ v₀ u v)
    (hw : IsGraphSolution ν ω g m K a p q w z)
    (hp : u₀ =ᵐ[ν] p) (hq : v₀ =ᵐ[ν] q)
    (hJ : J.OrdConnected) (hJ' : J ⊆ Ici a) (hK : K.OrdConnected) (hK' : K ⊆ Ici a)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    {μ : ℝ} (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x) :
    ∀ t ∈ J ∩ K, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t := by
  obtain ⟨U, V, hU, he⟩ := hu.spectral hJ hJ' hω hmω hg hmg hm.continuousOn
  obtain ⟨W, Z, hW, he'⟩ := hw.spectral hK hK' hω hmω hg hmg hm.continuousOn
  have H := hU.unique_ae_data hW hp hq hmω hω hg hm hμ hmμ hJ hK
  intro t ht
  have heq : ∀ᵐ y ∂ν, U t y = W t y ∧ V t y = Z t y :=
    H.mono fun _ hy => hy t ht (hJ' ht.1)
  exact ⟨((he t ht.1).1.trans (heq.mono fun _ hy => hy.1)).trans (he' t ht.2).1.symm,
    ((he t ht.1).2.trans (heq.mono fun _ hy => hy.2)).trans (he' t ht.2).2.symm⟩

/-- Testing the equation against any fixed quarter-power vector gives
a scalar derivative identity with both pivot pairings integrable. -/
theorem IsSolution.test_velocity [CompleteSpace E] (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) {G : ℝ} (hgrowth : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) {z : Y → E} (hz : MemLp z 2 ν)
    (hzq : MemLp (fun y => Real.sqrt (ω y) • z y) 2 ν) :
    let f := fun t y => acc (ω y) (g y) (m (strain ν ω (u t))) (u t y) (v t y)
    ∀ t ∈ J, Integrable (fun y => ⟪v t y, z y⟫) ν ∧ Integrable (fun y => ⟪f t y, z y⟫) ν ∧
      HasDerivWithinAt (fun s => ∫ y, ⟪v s y, z y⟫ ∂ν) (∫ y, ⟪f t y, z y⟫ ∂ν) J t := by
  intro f
  obtain ⟨Z, hZ⟩ := (Quarter.primal_iff hmω hω).mpr ⟨hz, hzq⟩
  obtain ⟨V, A, _, _, H⟩ := h.velocity_derivative hJ hω hmω hg hmg hgrowth hm
  have hp (s : ℝ) (hs : s ∈ J) :
      Integrable (fun y => ⟪v s y, z y⟫) ν ∧ ⟪V s, Z⟫ = ∫ y, ⟪v s y, z y⟫ ∂ν :=
    (Quarter.dual_riesz (ω := ω) (f := v s) (H s hs).1).pair hZ hω
  intro t ht
  have hq : Integrable (fun y => ⟪f t y, z y⟫) ν ∧ ⟪A t, Z⟫ = ∫ y, ⟪f t y, z y⟫ ∂ν :=
    (Quarter.dual_riesz (ω := ω) (f := f t) (H t ht).2.1).pair hZ hω
  refine ⟨(hp t ht).1, hq.1, ?_⟩
  have hd : HasDerivWithinAt (fun s => ⟪V s, Z⟫) ⟪A t, Z⟫ J t := by
    simpa only [inner_zero_right, zero_add] using
      (H t ht).2.2.inner ℝ (hasDerivWithinAt_const t J Z)
  rw [← hq.2]
  exact hd.congr_of_mem (fun s hs => (hp s hs).2.symm) ht

end Damping.Local
