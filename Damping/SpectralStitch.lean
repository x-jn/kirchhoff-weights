module

public import Damping.SpectralSeries
public import Damping.SpectralModel
public import Damping.LocalDefs

@[expose] public section

/-!
# Simultaneous modal representatives of a disjoint series

A mode on any one window is evaluated by its given formula at all
times. Outside the windows the pair is identically zero. Equality with
the Hilbert sum is needed only almost everywhere at a fixed time.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
  {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i))
  (hd : Pairwise (fun i j => Disjoint (B i) (B j)))

theorem projection_of_subset {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ T) {x : H} (hx : projection U ω hω S x = x) :
    projection U ω hω T x = x := by
  apply U.injective
  apply Lp.ext
  filter_upwards [projection_ae U ω hω hT x, fixed_ae_zero U ω hω hS hx] with y hy hz
  rw [hy]
  by_cases h : ω y ∈ T
  · exact indicator_of_mem (show y ∈ ω ⁻¹' T from h) _
  · rw [indicator_of_notMem (show y ∉ ω ⁻¹' T from h), hz (mt (@hs _) h)]

theorem projection_multiplies {S : Set ℝ} (hS : MeasurableSet S)
    {w : Y → ℝ} {x z : H} (hx : projection U ω hω S x = x)
    (hz : Spectral.Multiplies U w x z) : projection U ω hω S z = z := by
  apply U.injective
  apply Lp.ext
  filter_upwards [projection_ae U ω hω hS z, fixed_ae_zero U ω hω hS hx, hz]
    with y h1 h2 h3
  rw [h1]
  by_cases h : ω y ∈ S
  · exact indicator_of_mem (show y ∈ ω ⁻¹' S from h) _
  · rw [indicator_of_notMem (show y ∉ ω ⁻¹' S from h), h3, h2 h, smul_zero]

def stitch (B : ι → Set ℝ) (f : ι → Y → ℝ) (y : Y) : ℝ :=
  ∑' i, (ω ⁻¹' B i).indicator (f i) y

omit [MeasurableSpace Y] in
include hd in
theorem stitch_of_mem (f : ι → Y → ℝ) {i : ι} {y : Y} (hy : ω y ∈ B i) :
    stitch ω B f y = f i y := by
  rw [stitch, tsum_eq_single i]
  · exact indicator_of_mem (show y ∈ ω ⁻¹' B i from hy) _
  · intro j hj
    exact indicator_of_notMem (show y ∉ ω ⁻¹' B j from
      disjoint_left.mp (hd (Ne.symm hj)) hy) _

omit [MeasurableSpace Y] in
theorem stitch_of_notMem (f : ι → Y → ℝ) {y : Y} (hy : ω y ∉ ⋃ i, B i) :
    stitch ω B f y = 0 := by
  unfold stitch
  have h (i : ι) : (ω ⁻¹' B i).indicator (f i) y = 0 :=
    indicator_of_notMem (show y ∉ ω ⁻¹' B i from fun hi => hy (mem_iUnion.mpr ⟨i,hi⟩)) _
  simp_rw [h, tsum_zero]

section Countable
variable [Countable ι] {v : ι → H} {x : H} (hv : ∀ i, projection U ω hω (B i) (v i) = v i)
  (hx : HasSum v x)
include hB hv hx

theorem projection_iUnion_hasSum : projection U ω hω (⋃ i, B i) x = x := by
  refine (hx.mapL (projection U ω hω (⋃ i, B i))).unique ?_
  exact hx.congr_fun fun i => (projection_of_subset U ω hω (hB i) (MeasurableSet.iUnion hB)
    (subset_iUnion B i) (hv i))

include hd in
theorem stitch_hasSum {f : ι → Y → ℝ}
    (hf : ∀ i, ∀ᵐ y ∂ν, ω y ∈ B i → U (v i) y = f i y) :
    ⇑(U x) =ᵐ[ν] stitch ω B f := by
  have hm (i) : ∀ᵐ y ∂ν, ω y ∈ B i → U x y = f i y := by
    have h := projection_ae U ω hω (hB i) x
    rw [projection_hasSum U ω hω hB hd hv hx i] at h
    filter_upwards [h, hf i] with y hy hz hb
    rw [indicator_of_mem (show y ∈ ω ⁻¹' B i from hb)] at hy
    exact hy.symm.trans (hz hb)
  have hc := projection_iUnion_hasSum U ω hω hB hv hx
  filter_upwards [ae_all_iff.mpr hm, fixed_ae_zero U ω hω (MeasurableSet.iUnion hB) hc]
    with y hy hz
  by_cases h : ω y ∈ ⋃ i, B i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [stitch_of_mem ω hd _ hi]
    exact hy i hi
  · rw [stitch_of_notMem ω _ h, hz h]

include hd in
theorem multiplies_hasSum {z : ι → H} {w : Y → ℝ} {u : H}
    (hz : ∀ i, Spectral.Multiplies U w (v i) (z i)) (hu : HasSum z u) :
    Spectral.Multiplies U w x u := by
  have hz' i := projection_multiplies U ω hω (hB i) (hv i) (hz i)
  have hvx : ⇑(U x) =ᵐ[ν] stitch ω B (fun i => U (v i)) :=
    stitch_hasSum U ω hω hB hd hv hx fun _ => Eventually.of_forall fun _ _ => rfl
  have hzu : ⇑(U u) =ᵐ[ν] stitch ω B (fun i => U (z i)) :=
    stitch_hasSum U ω hω hB hd hz' hu fun _ => Eventually.of_forall fun _ _ => rfl
  have he : ∀ᵐ y ∂ν, ∀ i, U (z i) y = w y • U (v i) y :=
    ae_all_iff.mpr hz
  filter_upwards [hvx,hzu,he] with y h1 h2 h3
  rw [h1,h2]
  by_cases h : ω y ∈ ⋃ i, B i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [stitch_of_mem ω hd _ hi, stitch_of_mem ω hd _ hi, h3 i]
  · rw [stitch_of_notMem ω _ h, stitch_of_notMem ω _ h, smul_zero]

end Countable

variable {J : Set ℝ} {a : ℝ} {d : Y → ℝ} {c : ℝ → ℝ}

include hd in
/-- A null set independent of time is retained by disjoint stitching. -/
theorem stitch_isModal [Countable ι] {u v : ι → ℝ → Y → ℝ}
    (h : ∀ i, ∀ᵐ y ∂ν, ω y ∈ B i →
      Local.IsModal J a (ω y) (d y) c (u i a y) (v i a y)
        (fun t => u i t y) (fun t => v i t y)) :
    ∀ᵐ y ∂ν, Local.IsModal J a (ω y) (d y) c
      (stitch ω B (fun i => u i a) y) (stitch ω B (fun i => v i a) y)
      (fun t => stitch ω B (fun i => u i t) y) (fun t => stitch ω B (fun i => v i t) y) := by
  filter_upwards [ae_all_iff.mpr h] with y hy
  by_cases he : ω y ∈ ⋃ i, B i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp he
    simp only [stitch_of_mem ω hd _ hi]
    exact hy i hi
  · simp only [stitch_of_notMem ω _ he]
    refine ⟨rfl, rfl, fun t _ => ?_, fun t _ => ?_⟩
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    · simp only [smul_zero, sub_zero]
      exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

end Damping.Clusters
