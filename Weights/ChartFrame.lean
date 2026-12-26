module

public import Weights.ChartFrameRoot
public import Weights.ChartFrameTest

/-!
# Real coordinate frames and separation of vector fields

The frame converts the cometric pairing to the ordinary real inner
product. In the separation lemma, measurable changes of orthonormal frame
are allowed, since the local integrability estimate uses only the norm
of each testing vector.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace ContDiff

namespace Kirchhoff.Weights.Domains.Chart

variable {d : ℕ} {V : Set (Space d)}

/-- An isometry from the chart cotangent metric to the standard Euclidean
metric, depending continuously on the base point. -/
theorem exists_frame (G : Space d → Space d →L[ℝ] Space d) (ho : IsOpen V)
    (hg : ContDiffOn ℝ ∞ G V)
    (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫) :
    ∃ B : Space d → Space d →L[ℝ] Space d, ContinuousOn B V ∧
      (∀ z ∈ V, ∀ u v, ⟪B z u,B z v⟫ = ⟪G z u,v⟫) ∧
      ∀ z ∈ V, Function.Surjective (B z) :=
  exists_frame_of_continuousOn G
    (fun _ hz => (hg.contDiffAt (ho.mem_nhds hz)).continuousAt.continuousWithinAt) hs hp

theorem eq_zero_of_frame_pairing (B : Space d →L[ℝ] Space d) (hb : Function.Surjective B)
    {u : Space d} (h : ∀ i, ⟪B (dir i),u⟫ = 0) : u = 0 := by
  have ha : ContinuousLinearMap.adjoint B u = 0 := by
    apply PiLp.ext
    intro i
    have he := (ContinuousLinearMap.adjoint_inner_right B (dir i) u).trans (h i)
    simpa [dir, EuclideanSpace.inner_single_left] using he
  obtain ⟨v,hv⟩ := hb u
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪u,u⟫ = ⟪B v,u⟫ := by rw [hv]
    _ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_right, ha, inner_zero_right]

/-- A change of frame preserving the cometric need not be continuous
for this conclusion. -/
theorem continuousOn_norm_of_frame_pairing
    {G B : Space d → Space d →L[ℝ] Space d}
    (hg : ContinuousOn G V) (hb : ∀ z ∈ V, ∀ u v, ⟪B z u,B z v⟫ = ⟪G z u,v⟫)
    {u : Space d → Space d} (hu : ContinuousOn u V) :
    ContinuousOn (fun z => ‖B z (u z)‖) V := by
  have h : ContinuousOn (fun z => ⟪G z (u z),u z⟫) V := (hg.clm_apply hu).inner hu
  refine h.sqrt.congr ?_
  intro z hz
  change ‖B z (u z)‖ = Real.sqrt ⟪G z (u z),u z⟫
  rw [← hb _ hz, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

open MeasureTheory
open scoped ENNReal

/-- The product of a scalar test with a measurable frame column is a
legitimate L² test vector, and belongs to every other Lᵖ space as well. -/
theorem memLp_test_smul {μ : Measure (Space d)}
    (hfin : ∀ K : Set (Space d), IsCompact K → K ⊆ V → μ K < ⊤)
    (g : Space d → Space d) (hm : AEStronglyMeasurable g μ)
    (hc : ContinuousOn (fun y => ‖g y‖) V) (φ : Test V) (p : ℝ≥0∞) :
    MemLp (fun y => φ.f y • g y) p μ := by
  let K := tsupport φ.f
  have hk : IsCompact K := φ.compact
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr (hfin K hk φ.inside).ne
  have he : K.indicator (fun y => φ.f y • g y) = (fun y => φ.f y • g y) := by
    refine Set.indicator_eq_self.mpr (Function.support_subset_iff'.mpr ?_)
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  rw [← he, memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet]
  have hc' : ContinuousOn (fun y => ‖φ.f y • g y‖) K := by
    simp only [norm_smul]
    exact φ.smooth.continuous.norm.continuousOn.mul (hc.mono φ.inside)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc'
  refine MemLp.of_bound (φ.smooth.continuous.aestronglyMeasurable.smul hm.restrict) C ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  simpa only [norm_norm] using hC x hx

/-- Test against a finite family of frame fields, with a separate compactly
supported scalar multiplier for each index. -/
theorem ae_eq_zero_of_memLp_frame_test {μ : Measure (Space d)} (ho : IsOpen V)
    (hfin : ∀ K : Set (Space d), IsCompact K → K ⊆ V → μ K < ⊤)
    (u : Space d → Space d) (hu : MemLp u 2 μ)
    (B : Space d → Space d →L[ℝ] Space d)
    (hs : ∀ z ∈ V, Function.Surjective (B z))
    (hm : ∀ i, AEStronglyMeasurable (fun z => B z (dir i)) μ)
    (hc : ∀ i, ContinuousOn (fun z => ‖B z (dir i)‖) V)
    (h : ∀ i, ∀ φ : Test V, (∫ z, φ.f z * ⟪B z (dir i),u z⟫ ∂μ) = 0) :
    ∀ᵐ z ∂μ, z ∈ V → u z = 0 := by
  have hj (i : Fin d) : ∀ᵐ z ∂μ, z ∈ V → ⟪B z (dir i),u z⟫ = 0 :=
    ae_eq_zero_of_integral_test_mul_eq_zero ho
      (locallyIntegrableOn_inner_of_memLp ho hfin u hu _ (hm i) (hc i)) (h i)
  filter_upwards [ae_all_iff.mpr hj] with z hz hmem
  exact eq_zero_of_frame_pairing _ (hs _ hmem) (fun i => hz i hmem)

end Kirchhoff.Weights.Domains.Chart
