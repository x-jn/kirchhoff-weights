module

public import Damping.RegularityExchange
public import Damping.LocalDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Graph continuity and integrals of quadratic observables

The full squared graph distance is integrable. To deduce L¹ continuity of
a quadratic observable, clip its increment at three times the reference
density. The clipped part converges by dominated convergence, while the
excess is controlled by the squared graph distance.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local
namespace Regularity

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν μ : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

theorem density_nonneg {r : ℝ} (hr : 0 ≤ r) (x y : E) : 0 ≤ density r x y := by
  unfold density
  positivity

omit [InnerProductSpace ℝ E] in
private theorem norm_sub_sq (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x-y)) (norm_sub_le x y) 2
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

private theorem density_sub {r : ℝ} (hr : 0 ≤ r) (x y z w : E) :
    density r (x - z) (y - w) ≤ 2 * (density r x y + density r z w) := by
  unfold density
  rw [smul_sub, ← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [norm_sub_sq (r • x) (r • z), norm_sub_sq y w]

private theorem density_inc {r : ℝ} (hr : 0 ≤ r) (x y z w : E) :
    density r x y ≤ 2 * density r z w +
        2 * (‖x - z‖ ^ 2 + density r (x - z) (y - w)) := by
  have h := density_sub hr z w (z - x) (w - y)
  rw [sub_sub_cancel, sub_sub_cancel, show density r (z - x) (w - y) =
      density r (x - z) (y - w) from by
        simp only [density, smul_sub, norm_sub_rev (r • z), norm_sub_rev w]] at h
  linarith only [h, sq_nonneg ‖x - z‖]

/-- Every squared graph distance between two members of the domain is integrable. -/
theorem integrable_graph_diff {p q r s : Y → E}
    (h : InDomain ν ω p q) (h' : InDomain ν ω r s) (hω : ∀ y, 0 ≤ ω y)
    (hmω : Measurable ω) :
    Integrable (fun y => ‖p y - r y‖ ^ 2 +
      density (ω y) (p y - r y) (q y - s y)) ν := by
  have hp := h.measU.sub h'.measU
  have hq := h.measV.sub h'.measV
  have hx := hmω.aestronglyMeasurable.smul hp
  have hd : AEStronglyMeasurable (fun y => 1 + ω y) ν :=
    (measurable_const.add hmω : Measurable (fun y => 1 + ω y)).aestronglyMeasurable
  have hi := ((h.disp.add h'.disp).add (h.weighted.add h'.weighted)).const_mul (2 : ℝ)
  refine hi.mono' ((hp.norm.pow 2).add (hd.mul ((hx.norm.pow 2).add (hq.norm.pow 2))))
    (Eventually.of_forall fun y => ?_)
  change ‖‖p y - r y‖ ^ 2 + density (ω y) (p y - r y) (q y - s y)‖ ≤
    2 * ((‖p y‖ ^ 2 + ‖r y‖ ^ 2) + (density (ω y) (p y) (q y) + density (ω y) (r y) (s y)))
  rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (density_nonneg (hω y) _ _))]
  linarith only [norm_sub_sq (p y) (r y), density_sub (hω y) (p y) (q y) (r y) (s y)]

theorem integrable_observable {f : Y → ℝ} {p q : Y → E} {C : ℝ}
    (h : InDomain ν ω p q) (hμ : μ ≤ ν) (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ y ∂μ, |f y| ≤ C * density (ω y) (p y) (q y)) : Integrable f μ := by
  refine ((h.weighted.mono_measure hμ).const_mul C).mono' hf ?_
  simpa only [Real.norm_eq_abs] using hb

/-- Quadratic increments converge in L¹, even after restriction of the spectral measure. -/
theorem tendsto_L1 {f : ℝ → Y → ℝ} {C t : ℝ}
    (h : IsSolution ν ω g m J a u₀ v₀ u v) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hμ : μ ≤ ν) (ht : t ∈ J) (hC : 0 ≤ C)
    (hfm : ∀ s ∈ J, AEStronglyMeasurable (f s) μ)
    (hfc : ∀ᵐ y ∂μ, ContinuousWithinAt (fun s => f s y) J t)
    (hb : ∀ᶠ s in 𝓝[J] t, ∀ᵐ y ∂μ, |f s y| ≤ C * density (ω y) (u s y) (v s y)) :
    Tendsto (fun s => ∫ y, |f s y - f t y| ∂μ) (𝓝[J] t) (𝓝 0) := by
  let B := fun y => 3 * C * density (ω y) (u t y) (v t y)
  let gap := fun s y => ‖u s y - u t y‖ ^ 2 + density (ω y)
    (u s y - u t y) (v s y - v t y)
  let z := fun s y => min |f s y - f t y| (B y)
  have hB (y : Y) : 0 ≤ B y := mul_nonneg (by positivity) (density_nonneg (hω y) _ _)
  have hBi : Integrable B μ := ((h.domain t ht).weighted.mono_measure hμ).const_mul _
  have hbt := hb.self_of_nhdsWithin ht
  have hft := integrable_observable (h.domain t ht) hμ (hfm t ht) hbt
  have hi : ∀ᶠ s in 𝓝[J] t, Integrable (f s) μ := by
    filter_upwards [self_mem_nhdsWithin, hb] with s hs hs'
    exact integrable_observable (h.domain s hs) hμ (hfm s hs) hs'
  have hz : ∀ᶠ s in 𝓝[J] t, Integrable (z s) μ :=
    hi.mono fun _ hs => (hs.sub hft).abs.inf hBi
  have hzt : Tendsto (fun s => ∫ y, z s y ∂μ) (𝓝[J] t) (𝓝 0) := by
    rw [← integral_zero Y ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (F := z) B
      (hz.mono fun _ hs => hs.aestronglyMeasurable) ?_ hBi ?_
    · exact Eventually.of_forall fun s => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (show 0 ≤ z s y from le_min (abs_nonneg _) (hB y))]
        exact min_le_right _ _
    · filter_upwards [hfc] with y hy
      have hlim := (hy.tendsto.sub_const (f t y)).abs.min (tendsto_const_nhds (x := B y))
      simpa only [sub_self, abs_zero, min_eq_left (hB y)] using hlim
  have hgt : Tendsto (fun s => (∫ y, z s y ∂μ) + 2 * C * ∫ y, gap s y ∂ν)
      (𝓝[J] t) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hzt.add ((h.cont t ht).const_mul (2 * C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, hz, hi, hb] with s hs hzi hfi hsb
  have hgi : Integrable (gap s) ν := integrable_graph_diff (h.domain s hs) (h.domain t ht) hω hmω
  have hgn : 0 ≤ᵐ[ν] gap s := Eventually.of_forall fun y =>
    add_nonneg (sq_nonneg _) (density_nonneg (hω y) _ _)
  have hCm : 0 ≤ 2 * C := by positivity
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (integral_mono_measure hμ hgn hgi) hCm))
  rw [← integral_const_mul, ← integral_add hzi ((hgi.mono_measure hμ).const_mul _)]
  refine integral_mono_ae (hfi.sub hft).abs (hzi.add ((hgi.mono_measure hμ).const_mul _)) ?_
  filter_upwards [hsb, hbt, ae_mono hμ hgn] with y hsy hty hgap
  change |f s y - f t y| ≤ min |f s y - f t y| (B y) + 2 * C * gap s y
  rw [← sub_le_iff_le_add]
  apply le_min (sub_le_self _ (mul_nonneg hCm hgap))
  have hbound : density (ω y) (u s y) (v s y) ≤
      2 * density (ω y) (u t y) (v t y) + 2 * gap s y := density_inc (hω y) _ _ _ _
  unfold B
  linarith only [abs_sub (f s y) (f t y), hsy, hty, mul_le_mul_of_nonneg_left hbound hC]

theorem tendsto_integral_of_L1 {f : ℝ → Y → ℝ} {t : ℝ}
    (ht : t ∈ J) (hi : ∀ s ∈ J, Integrable (f s) ν)
    (h : Tendsto (fun s => ∫ y, |f s y - f t y| ∂ν) (𝓝[J] t) (𝓝 0)) :
    ContinuousWithinAt (fun s => ∫ y, f s y ∂ν) J t := by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_eq_abs, ← integral_sub (hi s hs) (hi t ht)]
  exact abs_integral_le_integral_abs

end Regularity
end Damping.Local

/-!
# Differentiation of the squared spectral gradient

The solution is only assumed continuous in the graph norm. The argument
does not use regularity of the Kirchhoff modulus or any particular damping.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν μ : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- The first variation of the squared gradient along a spectral path. -/
def strainRate (ν : Measure Y) (ω : Y → ℝ) (u v : Y → E) : ℝ :=
  ∫ y, 2 * ω y * ⟪ω y • u y, v y⟫ ∂ν

namespace Regularity

theorem inner_bound (x y : E) : 2 * |⟪x, y⟫| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  nlinarith only [abs_real_inner_le_norm x y, sq_nonneg (‖x‖ - ‖y‖)]

theorem strain_bound {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    |2 * r * ⟪r • x, y⟫| ≤ density r x y := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * r by positivity), density]
  linarith only [mul_le_mul_of_nonneg_left (inner_bound (r • x) y) hr,
    sq_nonneg ‖r • x‖, sq_nonneg ‖y‖]

theorem integrable_rate {p q : Y → E} (h : InDomain ν ω p q)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    Integrable (fun y => 2 * ω y * ⟪ω y • p y, q y⟫) ν := by
  have hx := hmω.aestronglyMeasurable.smul h.measU
  refine h.weighted.mono' ((aestronglyMeasurable_const.mul
    hmω.aestronglyMeasurable).mul (hx.inner h.measV)) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact strain_bound (hω y) _ _

theorem integrable_xsq {p q : Y → E} (h : InDomain ν ω p q)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    Integrable (fun y => ‖ω y • p y‖ ^ 2) ν := by
  refine h.weighted.mono' ((hmω.aestronglyMeasurable.smul h.measU).norm.pow 2)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hω y)))

theorem integrable_vsq {p q : Y → E} (h : InDomain ν ω p q) (hω : ∀ y, 0 ≤ ω y) :
    Integrable (fun y => ‖q y‖ ^ 2) ν := by
  refine h.weighted.mono' (h.measV.norm.pow 2) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hω y)))

theorem continuous_xv (h : IsSolution ν ω g m J a u₀ v₀ u v) :
    ∀ᵐ y ∂ν, ContinuousOn (fun t => ω y • u t y) J ∧ ContinuousOn (fun t => v t y) J := by
  filter_upwards [h.modes] with y hy
  exact ⟨fun t ht => ((hy.du t ht).const_smul (ω y)).continuousWithinAt,
    fun t ht => (hy.dv t ht).continuousWithinAt⟩

theorem continuous_rate (h : IsSolution ν ω g m J a u₀ v₀ u v) :
    ∀ᵐ y ∂ν, ContinuousOn (fun t => 2 * ω y * ⟪ω y • u t y, v t y⟫) J := by
  filter_upwards [continuous_xv h] with y hy
  exact continuousOn_const.mul (hy.1.inner hy.2)

theorem tendsto_rate (h : IsSolution ν ω g m J a u₀ v₀ u v) (hω : ∀ y, 0 ≤ ω y)
    (hmω : Measurable ω) {t : ℝ} (ht : t ∈ J) :
    Tendsto (fun s => ∫ y, |2 * ω y * ⟪ω y • u s y, v s y⟫ -
      2 * ω y * ⟪ω y • u t y, v t y⟫| ∂ν) (𝓝[J] t) (𝓝 0) := by
  refine tendsto_L1 (f := fun s y => 2 * ω y * ⟪ω y • u s y, v s y⟫)
    h hω hmω le_rfl ht zero_le_one
    (fun s hs => (integrable_rate (h.domain s hs) hω hmω).aestronglyMeasurable)
    ((continuous_rate h).mono fun _ hy => hy t ht) ?_
  exact Eventually.of_forall fun s => Eventually.of_forall fun y => by
    rw [one_mul]
    exact strain_bound (hω y) _ _

end Regularity

namespace IsSolution

open Regularity

theorem continuousOn_strainRate (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    ContinuousOn (fun s => strainRate ν ω (u s) (v s)) J :=
  fun _ ht => Regularity.tendsto_integral_of_L1
    (f := fun s y => 2 * ω y * ⟪ω y • u s y, v s y⟫) ht
    (fun s hs => integrable_rate (h.domain s hs) hω hmω) (tendsto_rate h hω hmω ht)

theorem hasDerivWithinAt_strain (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s => strain ν ω (u s))
      (strainRate ν ω (u t) (v t)) J t := by
  refine Exchange.hasDerivWithinAt_integral
    (f := fun s y => ‖ω y • u s y‖ ^ 2)
    (g := fun s y => 2 * ω y * ⟪ω y • u s y, v s y⟫)
    hJ (fun s hs => integrable_xsq (h.domain s hs) hω hmω)
    (fun s hs => integrable_rate (h.domain s hs) hω hmω) ?_
    (continuous_rate h) ht (tendsto_rate h hω hmω ht)
  filter_upwards [h.modes] with y hy
  intro s hs
  simpa only [Pi.smul_apply, real_inner_smul_right, mul_assoc]
    using ((hy.du s hs).const_smul (ω y)).norm_sq

theorem continuousOn_strain (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) :
    ContinuousOn (fun s => strain ν ω (u s)) J :=
  fun _ ht => (h.hasDerivWithinAt_strain hJ hω hmω ht).continuousWithinAt

theorem continuousOn_coefficient (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hm : ContinuousOn m (Ici 0)) :
    ContinuousOn (fun s => m (strain ν ω (u s))) J :=
  hm.comp (h.continuousOn_strain hJ hω hmω)
    (fun _ _ => mem_Ici.mpr (integral_nonneg fun _ => sq_nonneg _))

end IsSolution
end Damping.Local
