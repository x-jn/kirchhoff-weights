module

public import Weights.DomainTests
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-!
# Real L² in one chart

We use the pushforward of the restricted measure. Neither the manifold nor
the chart has to have finite total volume. All comparisons of representatives
work modulo null sets, even when the chart or its inverse is not measurable
outside the corresponding open set.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Kirchhoff.Weights.Domains.Chart

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- A function in coordinates, extended by zero off the chart source. -/
def extend (e : OpenPartialHomeomorph M (Space d)) (f : Space d → ℝ) : M → ℝ :=
  e.source.indicator (f ∘ e)

variable (e : OpenPartialHomeomorph M (Space d))

theorem extend_apply {x : M} (hx : x ∈ e.source) (f : Space d → ℝ) :
    extend e f x = f (e x) :=
  indicator_of_mem hx _

theorem extend_zero {x : M} (hx : x ∉ e.source) (f : Space d → ℝ) :
    extend e f x = 0 :=
  indicator_of_notMem hx _

theorem extend_symm {y : Space d} (hy : y ∈ e.target) (f : Space d → ℝ) :
    extend e f (e.symm y) = f y := by
  rw [extend_apply e (e.map_target hy), e.right_inv hy]

theorem extend_add (f g : Space d → ℝ) :
    extend e (f + g) = extend e f + extend e g := by
  ext x
  by_cases h : x ∈ e.source
  · simp only [Pi.add_apply, extend_apply e h]
  · simp only [Pi.add_apply, extend_zero e h, add_zero]

theorem extend_smul (c : ℝ) (f : Space d → ℝ) :
    extend e (c • f) = c • extend e f := by
  ext x
  by_cases h : x ∈ e.source
  · simp only [Pi.smul_apply, extend_apply e h]
  · simp only [Pi.smul_apply, extend_zero e h, smul_zero]

variable [MeasurableSpace M] [BorelSpace M] (ν : Measure M)

/-- The coordinate measure, including any volume density of the chart. -/
def chartMeasure : Measure (Space d) :=
  (ν.restrict e.source).map e

theorem chart_aemeasurable : AEMeasurable e (ν.restrict e.source) :=
  e.continuousOn.aemeasurable e.open_source.measurableSet

theorem ae_target : ∀ᵐ y ∂chartMeasure e ν, y ∈ e.target := by
  apply (ae_map_iff (chart_aemeasurable e ν) e.open_target.measurableSet).2
  exact (ae_restrict_mem e.open_source.measurableSet).mono fun _ hx => e.map_source hx

theorem chart_symm_aemeasurable : AEMeasurable e.symm (chartMeasure e ν) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_target e ν)]
  exact e.symm.continuousOn.aemeasurable e.open_target.measurableSet

theorem map_symm_chartMeasure :
    (chartMeasure e ν).map e.symm = ν.restrict e.source := by
  have he : (e.symm ∘ e) =ᵐ[ν.restrict e.source] id := by
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    exact e.left_inv hx
  exact (AEMeasurable.map_map_of_aemeasurable
    (chart_symm_aemeasurable e ν) (chart_aemeasurable e ν)).trans
    ((Measure.map_congr he).trans Measure.map_id)

theorem chartMeasure_apply {W : Set (Space d)} (hm : MeasurableSet W) :
    chartMeasure e ν W = ν (e.source ∩ e ⁻¹' W) := by
  rw [chartMeasure, Measure.map_apply_of_aemeasurable (chart_aemeasurable e ν) hm,
    Measure.restrict_apply' e.open_source.measurableSet, inter_comm]

theorem chartMeasure_pos [ν.IsOpenPosMeasure] (W : Set (Space d)) (ho : IsOpen W)
    (hne : W.Nonempty) (hi : W ⊆ e.target) : 0 < chartMeasure e ν W := by
  rw [chartMeasure_apply e ν ho.measurableSet]
  apply (e.isOpen_inter_preimage ho).measure_pos ν
  obtain ⟨y,hy⟩ := hne
  exact ⟨e.symm y, e.map_target (hi hy), mem_preimage.mpr ((e.right_inv (hi hy)).symm ▸ hy)⟩

/-- Compact sets inside the chart have finite coordinate measure whenever
the ambient measure is finite on compact sets. -/
theorem chartMeasure_compact_lt_top [IsFiniteMeasureOnCompacts ν] {K : Set (Space d)}
    (hk : IsCompact K) (hi : K ⊆ e.target) : chartMeasure e ν K < ∞ := by
  rw [chartMeasure_apply e ν hk.measurableSet]
  have hc : IsCompact (e.symm '' K) := hk.image_of_continuousOn
    (e.symm.continuousOn.mono hi)
  refine lt_of_le_of_lt (measure_mono ?_) hc.measure_lt_top
  intro x hx
  exact ⟨e x, hx.2, e.left_inv hx.1⟩

theorem memLp_chartMeasure [IsFiniteMeasureOnCompacts ν] {f : Space d → ℝ}
    (hc : Continuous f) (hs : HasCompactSupport f) (hi : tsupport f ⊆ e.target)
    (p : ℝ≥0∞) : MemLp f p (chartMeasure e ν) :=
  (hc.memLp_top_of_hasCompactSupport hs (chartMeasure e ν)).mono_exponent_of_measure_support_ne_top
    (fun _ => image_eq_zero_of_notMem_tsupport)
    (chartMeasure_compact_lt_top e ν hs hi).ne le_top

theorem extend_congr {f g : Space d → ℝ} (h : f =ᵐ[chartMeasure e ν] g) :
    extend e f =ᵐ[ν] extend e g := by
  have ha : ∀ᵐ x ∂ν.restrict e.source, f (e x) = g (e x) :=
    ae_of_ae_map (chart_aemeasurable e ν) h
  filter_upwards [ae_imp_of_ae_restrict ha] with x hx
  by_cases hxs : x ∈ e.source
  · rw [extend_apply e hxs, extend_apply e hxs, hx hxs]
  · rw [extend_zero e hxs, extend_zero e hxs]

/-- No measurability assumption on a representative is needed. The reverse
implication uses the chart inverse on the full-measure target. -/
theorem memLp_extend_iff {f : Space d → ℝ} {p : ℝ≥0∞} :
    MemLp (extend e f) p ν ↔ MemLp f p (chartMeasure e ν) := by
  constructor
  · intro h
    have hu : MemLp (extend e f) p ((chartMeasure e ν).map e.symm) := by
      rw [map_symm_chartMeasure]
      exact h.restrict _
    exact MemLp.ae_eq ((ae_target e ν).mono fun _ hy => extend_symm e hy f)
      (hu.comp_of_map (chart_symm_aemeasurable e ν))
  · intro h
    apply (memLp_indicator_iff_restrict e.open_source.measurableSet.nullMeasurableSet).mpr
    exact h.comp_of_map (chart_aemeasurable e ν)

theorem eLpNorm_extend {f : Space d → ℝ} {p : ℝ≥0∞} (h : MemLp f p (chartMeasure e ν)) :
    eLpNorm (extend e f) p ν = eLpNorm f p (chartMeasure e ν) := by
  rw [extend, eLpNorm_indicator_eq_eLpNorm_restrict e.open_source.measurableSet.nullMeasurableSet]
  exact (eLpNorm_map_measure h.aestronglyMeasurable (chart_aemeasurable e ν)).symm

/-- Isometric extension of the real coordinate L² space into the ambient L² space. -/
def embed : Lp ℝ 2 (chartMeasure e ν) →ₗᵢ[ℝ] Lp ℝ 2 ν where
  toFun u := ((memLp_extend_iff e ν).mpr (Lp.memLp u)).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    rw [← extend_add]
    exact extend_congr e ν (Lp.coeFn_add u v)
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    rw [← extend_smul]
    exact extend_congr e ν (Lp.coeFn_smul c u)
  norm_map' u := by
    change ‖((memLp_extend_iff e ν).mpr (Lp.memLp u)).toLp (extend e u)‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_extend e ν (Lp.memLp u)]

theorem embed_ae (u : Lp ℝ 2 (chartMeasure e ν)) :
    (embed e ν u : M → ℝ) =ᵐ[ν] extend e u :=
  ((memLp_extend_iff e ν).mpr (Lp.memLp u)).coeFn_toLp

theorem exists_embed_of_ae (f : Space d → ℝ) (u : Lp ℝ 2 ν)
    (hu : (u : M → ℝ) =ᵐ[ν] extend e f) :
    ∃ v : Lp ℝ 2 (chartMeasure e ν),
      (v : Space d → ℝ) =ᵐ[chartMeasure e ν] f ∧ embed e ν v = u := by
  have hf : MemLp f 2 (chartMeasure e ν) :=
    (memLp_extend_iff e ν).mp (MemLp.ae_eq hu (Lp.memLp u))
  refine ⟨hf.toLp f, hf.coeFn_toLp, Lp.ext ?_⟩
  exact ((embed_ae e ν _).trans (extend_congr e ν hf.coeFn_toLp)).trans hu.symm

/-- The range consists exactly of classes vanishing almost everywhere off
the chart source. -/
theorem mem_range_embed_iff (u : Lp ℝ 2 ν) :
    u ∈ LinearMap.range (embed e ν).toLinearMap ↔ ∀ᵐ x ∂ν, x ∉ e.source → u x = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    filter_upwards [embed_ae e ν v] with x hx hxs
    exact hx.trans (extend_zero e hxs _)
  · intro hu
    have he : (u : M → ℝ) =ᵐ[ν] extend e (u ∘ e.symm) := by
      filter_upwards [hu] with x hx
      by_cases h : x ∈ e.source
      · rw [extend_apply e h, Function.comp_apply, e.left_inv h]
      · rw [extend_zero e h, hx h]
    obtain ⟨v, -, hv⟩ := exists_embed_of_ae e ν _ u he
    exact ⟨v, hv⟩

end Kirchhoff.Weights.Domains.Chart
