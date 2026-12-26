module

public import Weights.ChartVolumeGlueBasic
public import Weights.ChartJacobian
public import Weights.ChartSelect
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Agreement of local Riemannian volumes

On a Borel subset of a chart overlap, coordinate transition is injective
and differentiable. The change of variables formula for nonnegative
integrals and the determinant identity for the cometric imply equality
of the two transported measures, even on sets of infinite measure.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Cometric

open MeasureTheory Set
open scoped ContDiff Manifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem measurable_chart_preimage (e : OpenPartialHomeomorph M (Space d))
    {s : Set M} (hs : MeasurableSet s) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' s) := by
  have ht : MeasurableSet (((↑) : e.target → Space d) ⁻¹' (e.symm ⁻¹' s)) :=
    (continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn).measurable hs
  simpa only [Subtype.image_preimage_coe] using e.open_target.measurableSet.subtype_image ht

variable [ChartedSpace (Space d) M] [IsManifold 𝓘(ℝ, Space d) ∞ M]

/-- On any measurable subset of a common chart source the two prescribed
volume measures have exactly the same value. -/
theorem localVolume_agree (g : Cometric d M) (i j : M) (s : Set M) (hs : MeasurableSet s)
    (hi : s ⊆ (coords d i).source) (hj : s ⊆ (coords d j).source) :
    g.localVolume i s = g.localVolume j s := by
  let e := coords d i
  let f := coords d j
  let V := e.target ∩ e.symm ⁻¹' s
  let W := f.target ∩ f.symm ⁻¹' s
  let T := «change» (d := d) i j
  have hV : MeasurableSet V := measurable_chart_preimage e hs
  have hinj : InjOn T V := fun _ hy _ hz h =>
    e.symm.injOn hy.1 hz.1 (f.injOn (hj hy.2) (hj hz.2) h)
  have himage : T '' V = W := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      refine ⟨f.map_source (hj hy.2), ?_⟩
      change f.symm (f (e.symm y)) ∈ s
      rw [f.left_inv (hj hy.2)]
      exact hy.2
    · intro z hz
      refine ⟨e (f.symm z), ⟨e.map_source (hi hz.2), ?_⟩, ?_⟩
      · change e.symm (e (f.symm z)) ∈ s
        rw [e.left_inv (hi hz.2)]
        exact hz.2
      · change f (e.symm (e (f.symm z))) = z
        rw [e.left_inv (hi hz.2), f.right_inv hz.1]
  have hd (y : Space d) (hy : y ∈ V) : HasFDerivWithinAt T (fderiv ℝ T y) V y := by
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' f.source) :=
      e.symm.isOpen_inter_preimage f.open_source
    exact (((smooth_change (d := d) i j).contDiffAt
      (ho.mem_nhds ⟨hy.1,hj hy.2⟩)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [g.localVolume_apply i s hs, g.localVolume_apply j s hs]
  change (∫⁻ y in V, ENNReal.ofReal (g.ρ i y)) = ∫⁻ z in W, ENNReal.ofReal (g.ρ j z)
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV hd hinj]
  exact setLIntegral_congr_fun hV fun y hy => g.ofReal_density_change i j y hy.1 (hj hy.2)

end Kirchhoff.Weights.Domains.Chart.Cometric
