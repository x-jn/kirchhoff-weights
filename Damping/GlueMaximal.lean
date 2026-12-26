module

public import Damping.GlueContinuation
public import Damping.Local
public import Damping.Uniqueness
public import Damping.Statement
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

/-!
# The maximal Kirchhoff trajectory

This module discharges the local existence and uniqueness inputs to
the continuation argument. The solution can be extended past a finite
endpoint exactly when the total variation of its strain there is finite.
The proof works on an arbitrary measure space with nonnegative frequency
and Borel damping, even on the kernel.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {T : ℝ}

/-- A given global solution also determines all its restrictions, including
their almost-everywhere modal representatives outside one fixed null set. -/
theorem IsSolution.globallySolvable (hs : IsSolution ν ω g m (Ici 0) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hLaw : KirchhoffLaw m) : GloballySolvable ν ω g m u₀ v₀ := by
  obtain ⟨hm, μ, hμ, hmμ⟩ := hLaw
  refine ⟨u, v, hs, ?_⟩
  intro J hJ w z hw
  filter_upwards [hs.unique hw hmω hω hg hm hμ hmμ ordConnected_Ici hJ]
    with y hy t ht ht₀
  exact hy t ⟨mem_Ici.mpr ht₀, ht⟩ ht₀

/-- Identifying the strain derivative under the time integral also covers
the right derivative at zero. No value of the derivative at T is used. -/
theorem IsSolution.variation_eq_lintegral
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    (∫⁻ z in Ico 0 T, ENNReal.ofReal
      |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) =
      ∫⁻ z in Ico 0 T, ENNReal.ofReal |strainRate ν ω (u z) (v z)| := by
  apply setLIntegral_congr_fun measurableSet_Ico
  intro z hz
  have heq := (hs.hasDerivWithinAt_strain ordConnected_Ico hω hmω hz).derivWithin
    (uniqueDiffOn_Ico 0 T z hz)
  exact congrArg (fun r : ℝ => ENNReal.ofReal |r|) heq

variable [CompleteSpace E]

/-- The original representative can be retained throughout the old
interval, not just up to a spectral null set for each separate time. -/
theorem IsSolution.extend_iff_finite_variation
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m) :
    (∃ b : ℝ, T < b ∧ ∃ U V, IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ U V ∧
      ∀ t ∈ Ico 0 T, U t = u t ∧ V t = v t) ↔
      (∫⁻ z in Ico 0 T, ENNReal.ofReal
        |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) < ⊤ := by
  rw [hs.variation_eq_lintegral hmω hω, ← hs.finite_variation_iff hmω hω]
  constructor
  · rintro ⟨b, hb, U, V, hU, heq⟩
    have hsub : Ico 0 T ⊆ Icc 0 b := fun _ ht => ⟨ht.1, ht.2.le.trans hb.le⟩
    have hint := (hU.continuousOn_strainRate hω hmω).abs.integrableOn_Icc (μ := volume)
    refine (hint.mono_set hsub).congr_fun ?_ measurableSet_Ico
    intro t ht
    exact congrArg abs (congrArg₂ (strainRate ν ω) (heq t ht).1 (heq t ht).2)
  · intro hf
    obtain ⟨hm, μ, hμ, hmμ⟩ := hLaw
    have hl := uniformLocal ν E hmω hmg hω hg hm hμ hmμ
    obtain ⟨b, ⟨U, V, hU⟩, hb⟩ :=
      hl.reach_past_of_finite_variation hs hD hmω hω hg hm hμ hmμ hf
    refine ⟨b, hb, (fun t => if t < T then u t else U t),
      (fun t => if t < T then v t else V t), hU.congr_modes ?_, ?_⟩
    · filter_upwards [hU.unique hs hmω hω hg hm hμ hmμ ordConnected_Icc ordConnected_Ico]
        with y hy t ht
      by_cases h : t < T
      · simpa only [ite_eq_left h] using hy t ⟨ht, ht.1, h⟩ ht.1
      · simp [h]
    · intro t ht
      simp [ht.2]

/-- The maximal-lifetime alternative, with the full variation limit from the left
and divergence interpreted as an extended integral. The finite solution is
unique and every forward solution with the same initial data is its restriction. -/
theorem maximal_variation_of_equation
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m) :
    GloballySolvable ν ω g m u₀ v₀ ∨
    ∃ T : ℝ, 0 < T ∧ ∃ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ w z, IsSolution ν ω g m J 0 u₀ v₀ w z →
        (∀ t ∈ J, 0 ≤ t → t < T) ∧
        ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) ∧
      Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop ∧
      Tendsto (fun t => ∫ z in (0:ℝ)..t, |strainRate ν ω (u z) (v z)|) (𝓝[<] T) atTop ∧
      (∫⁻ z in Ico 0 T, ENNReal.ofReal
        |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) = ⊤ := by
  obtain ⟨hm, μ, hμ, hmμ⟩ := hLaw
  have hl := uniformLocal ν E hmω hmg hω hg hm hμ hmμ
  have hu := uniqueClosed_of_equation (ν := ν) u₀ v₀ hmω hω hg hm hμ hmμ
  rcases maximal_variation hl hu hD hmω hω hg hm hμ hmμ with
    ⟨u, v, hs⟩ | ⟨T, hT, u, v, hs, hvar, hne, hmax⟩
  · exact Or.inl (hs.globallySolvable hmω hω hg ⟨hm, μ, hμ, hmμ⟩)
  refine Or.inr ⟨T, hT, u, v, hs, ?_, hl.tendsto_density hT hs hmax, hvar, ?_⟩
  · intro J hJ w z hw
    have hsub (t : ℝ) (ht : t ∈ J) (ht₀ : 0 ≤ t) : t < T :=
      hmax t ⟨w, z, hw.restrictTo (hJ.out hw.start ht) (left_mem_Icc.mpr ht₀)⟩
    refine ⟨hsub, ?_⟩
    filter_upwards [hs.unique hw hmω hω hg hm hμ hmμ ordConnected_Ico hJ]
      with y hy t ht ht₀
    exact hy t ⟨⟨ht₀, hsub t ht ht₀⟩, ht⟩ ht₀
  · rw [hs.variation_eq_lintegral hmω hω]
    by_contra h
    exact hne ((hs.finite_variation_iff hmω hω).mpr (lt_top_iff_ne_top.mpr h))

/-- A variation bound on every hypothetical finite lifetime implies unique
global existence. No regularity of the damping beyond measurability is used. -/
theorem globallySolvable_of_variation_bound
    (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m)
    (hbound : ∀ T : ℝ, 0 < T → ∀ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v →
      ∃ M : ℝ, ∀ᶠ t in 𝓝[<] T, (∫ z in (0:ℝ)..t, |strainRate ν ω (u z) (v z)|) ≤ M) :
    GloballySolvable ν ω g m u₀ v₀ := by
  rcases maximal_variation_of_equation hD hmω hω hmg hg hLaw with
    h | ⟨T, hT, u, v, hs, _, _, hdiv, _⟩
  · exact h
  obtain ⟨M, hM⟩ := hbound T hT u v hs
  obtain ⟨_, ht, hgt⟩ := (hM.and (hdiv.eventually (eventually_gt_atTop M))).exists
  exact False.elim (hgt.not_ge ht)

end Damping.Local
