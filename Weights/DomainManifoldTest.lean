module

public import Weights.ChartMeasure
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Extending compactly supported chart tests by zero
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  (e : OpenPartialHomeomorph M (Space d))

omit [T2Space M] in
theorem compact_image (φ : Test e.target) : IsCompact (e.symm '' tsupport φ.f) :=
  φ.compact.image_of_continuousOn (e.symm.continuousOn.mono φ.inside)

theorem support_extend (φ : Test e.target) :
    tsupport (extend e φ.f) ⊆ e.symm '' tsupport φ.f := by
  apply closure_minimal _ (compact_image e φ).isClosed
  intro p hp
  have hs : p ∈ e.source := by
    by_contra h
    exact hp (extend_zero e h _)
  refine ⟨e p,subset_tsupport _ ?_,e.left_inv hs⟩
  exact fun h => hp ((extend_apply e hs _).trans h)

theorem compact_extend (φ : Test e.target) : HasCompactSupport (extend e φ.f) :=
  (compact_image e φ).of_isClosed_subset (isClosed_tsupport _) (support_extend e φ)

theorem inside_extend (φ : Test e.target) : tsupport (extend e φ.f) ⊆ e.source := by
  intro p hp
  obtain ⟨y,hy,rfl⟩ := support_extend e φ hp
  exact e.map_target (φ.inside hy)

variable [ChartedSpace (Space d) M]

theorem smooth_extend (he : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e e.source)
    (φ : Test e.target) : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (extend e φ.f) := by
  apply contMDiff_of_locally_contMDiffOn
  intro p
  by_cases hp : p ∈ e.source
  · exact ⟨e.source,e.open_source,hp,
      (φ.smooth.contMDiff.comp_contMDiffOn he).congr (fun _ h => extend_apply e h _)⟩
  · refine ⟨(tsupport (extend e φ.f))ᶜ,(isClosed_tsupport _).isOpen_compl,
      mt (fun h => inside_extend e φ h) hp, ?_⟩
    exact (contMDiffOn_const (c := (0 : ℝ))).congr
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx)

end Kirchhoff.Weights.Domains.Chart
