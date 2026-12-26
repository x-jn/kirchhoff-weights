module

public import Damping.LocalGraphSolution
public import Damping.LocalMotionReconstruct
public import Damping.LocalJoint
public import Damping.GluePaste

@[expose] public section

/-!
# Equivalence of graph-space motion and the spectral solution concept

Equations in L² and in the dual quarter-power space are identities of
equivalence classes. They give representatives solving all modal equations
simultaneously. This does not assert a common exceptional set for arbitrary
representatives of the input L² curves.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- A jointly strongly measurable realization that is itself a solution,
obtained by changing the original functions on a fixed spectral null set. -/
theorem IsSolution.measurable_realization (h : IsSolution ν ω g m J a u₀ v₀ u v) :
    ∃ w z : ℝ → Y → E, IsSolution ν ω g m J a u₀ v₀ w z ∧
      (∀ᵐ y ∂ν, ∀ t ∈ J, u t y = w t y ∧ v t y = z t y) ∧
      StronglyMeasurable (fun ty : J × Y => (w ty.1 ty.2, z ty.1 ty.2)) ∧
      (∀ y, ContinuousOn (fun t => (w t y, z t y)) J) := by
  classical
  obtain ⟨F, hF, hc, he⟩ := h.joint
  let U := fun t => if ht : t ∈ J then F ⟨t, ht⟩ else 0
  let w := fun t y => (U t y).1
  let z := fun t y => (U t y).2
  have hU (t : ℝ) (ht : t ∈ J) : U t = F ⟨t, ht⟩ := dite_eq_left ht
  have heq : ∀ᵐ y ∂ν, ∀ t ∈ J, u t y = w t y ∧ v t y = z t y := by
    filter_upwards [he] with y hy
    intro t ht
    unfold w z
    rw [hU t ht, hy]
    exact ⟨rfl, rfl⟩
  refine ⟨w, z, h.congr_modes heq, heq, ?_, ?_⟩
  · have eq : (fun ty : J × Y => (w ty.1 ty.2, z ty.1 ty.2)) = Function.uncurry F := by
      funext ty
      change (w ty.1 ty.2, z ty.1 ty.2) = F ty.1 ty.2
      simp only [w, z, hU _ ty.1.2]
    exact eq.symm ▸ hF
  · intro y
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : Set.domRestrict J (fun t => (w t y, z t y)) = fun t => F t y := by
      funext t
      change (w t y, z t y) = F t y
      simp only [w, z, hU _ t.2]
    rw [eq]
    exact hc y

variable [CompleteSpace E]

/-- Recover a spectral solution on any interval with first point `a`.
For this direction, the graph-space equations already contain the
integrability of the acceleration, so no growth bound on damping is used. -/
theorem IsGraphSolution.spectral (h : IsGraphSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hJ' : J ⊆ Ici a)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hm : ContinuousOn m (Ici 0)) :
    ∃ w z : ℝ → Y → E, IsSolution ν ω g m J a u₀ v₀ w z ∧
      ∀ t ∈ J, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t := by
  have hc : ContinuousOn (fun t => m (strain ν ω (u t))) J :=
    hm.comp (h.continuousOn_strain hω hmω) (fun _ _ => mem_Ici.mpr (integral_nonneg fun _ => sq_nonneg _))
  obtain ⟨w, z, he, hw⟩ := h.motion.reconstruct hJ h.start hJ' hc hω hmω hg hmg
    (h.domain a h.start) (.refl _ _) (.refl _ _)
  have h' := h.congr he
  refine ⟨w, z, ⟨h.start, h'.domain, h'.cont, ?_⟩, he⟩
  filter_upwards [h.initialU, h.initialV] with y hu hv
  refine ⟨(hw y).initialU.trans hu, (hw y).initialV.trans hv, (hw y).du, ?_⟩
  intro t ht
  rw [← IsGraphSolution.strain_congr (ω := ω) (he t ht).1]
  exact (hw y).dv t ht

/-- The graph-space equations are equivalent to the existence of a
spectral solution representing the given trajectory at every time. -/
theorem graph_iff_spectral (hJ : J.OrdConnected) (hJ' : J ⊆ Ici a)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    {G : ℝ} (hgrowth : ∀ y, g y ≤ G * (1 + ω y)) (hm : ContinuousOn m (Ici 0)) :
    IsGraphSolution ν ω g m J a u₀ v₀ u v ↔
      ∃ w z : ℝ → Y → E, IsSolution ν ω g m J a u₀ v₀ w z ∧
        ∀ t ∈ J, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t := by
  refine ⟨fun h => h.spectral hJ hJ' hω hmω hg hmg hm, ?_⟩
  rintro ⟨w, z, hw, he⟩
  exact (hw.graph hJ hω hmω hg hmg hgrowth hm).congr
    (fun t ht => ⟨(he t ht).1.symm, (he t ht).2.symm⟩)

/-- The representatives can additionally be taken jointly strongly
measurable and continuous in time at every spectral parameter. -/
theorem IsGraphSolution.joint (h : IsGraphSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hJ' : J ⊆ Ici a)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hm : ContinuousOn m (Ici 0)) :
    ∃ w z : ℝ → Y → E, IsSolution ν ω g m J a u₀ v₀ w z ∧
      (∀ t ∈ J, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t) ∧
      StronglyMeasurable (fun ty : J × Y => (w ty.1 ty.2, z ty.1 ty.2)) ∧
      (∀ y, ContinuousOn (fun t => (w t y, z t y)) J) := by
  obtain ⟨w, z, hw, he⟩ := h.spectral hJ hJ' hω hmω hg hmg hm
  obtain ⟨W, Z, hW, hZ, hmW, hcW⟩ := hw.measurable_realization
  exact ⟨W, Z, hW, fun t ht =>
    ⟨(he t ht).1.trans (hZ.mono fun _ hy => (hy t ht).1),
      (he t ht).2.trans (hZ.mono fun _ hy => (hy t ht).2)⟩, hmW, hcW⟩

end Damping.Local
