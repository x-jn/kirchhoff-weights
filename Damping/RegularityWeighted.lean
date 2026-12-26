module

public import Damping.RegularityStrain

@[expose] public section

/-!
# Weighted quadratic observables

These estimates also apply to indicators of Borel frequency bands, including
the high-frequency factors required in the dissipation argument.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν μ : Measure Y} {ω g w : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a G : ℝ} {u₀ v₀ : Y → E} {u v p : ℝ → Y → E}

namespace Regularity

/-- Local-in-time bounds are enough for L¹ continuity. -/
theorem tendsto_L1_local {f : ℝ → Y → ℝ} {C : ℝ → ℝ}
    (h : IsSolution ν ω g m J a u₀ v₀ u v) (hω : ∀ y, 0 ≤ ω y)
    (hmω : Measurable ω) (hμ : μ ≤ ν)
    (hfm : ∀ s ∈ J, AEStronglyMeasurable (f s) μ)
    (hfc : ∀ᵐ y ∂μ, ContinuousOn (fun s => f s y) J)
    (hC : ContinuousOn C J) (hCp : ∀ s ∈ J, 0 ≤ C s)
    (hb : ∀ s ∈ J, ∀ᵐ y ∂μ, |f s y| ≤ C s * density (ω y) (u s y) (v s y))
    {t : ℝ} (ht : t ∈ J) :
    Tendsto (fun s => ∫ y, |f s y - f t y| ∂μ) (𝓝[J] t) (𝓝 0) := by
  have hCt : 0 ≤ C t + 1 := add_nonneg (hCp t ht) zero_le_one
  refine tendsto_L1 h hω hmω hμ ht hCt hfm (hfc.mono fun _ hy => hy t ht) ?_
  have ht' : ∀ᶠ s in 𝓝[J] t, C s < C t + 1 :=
    (hC t ht).tendsto.eventually (gt_mem_nhds (lt_add_one (C t)))
  filter_upwards [self_mem_nhdsWithin, ht'] with s hs hcs
  filter_upwards [hb s hs] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_right hcs.le (density_nonneg (hω y) _ _))

theorem weighted_sq_le {r w : ℝ} {p x y : E}
    (hw : |w| ≤ G * (1 + r)) (hp : ‖p‖ ^ 2 ≤ ‖r • x‖ ^ 2 + ‖y‖ ^ 2) :
    |w * ‖p‖ ^ 2| ≤ G * density r x y := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p‖), density, ← mul_assoc]
  exact mul_le_mul hw hp (sq_nonneg _) ((abs_nonneg _).trans hw)

theorem continuousOn_weighted_sq (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hpm : ∀ s ∈ J, AEStronglyMeasurable (p s) ν)
    (hpc : ∀ᵐ y ∂ν, ContinuousOn (fun s => p s y) J)
    (hpb : ∀ s y, ‖p s y‖ ^ 2 ≤ ‖ω y • u s y‖ ^ 2 + ‖v s y‖ ^ 2)
    (hw : Measurable w) (hG : 0 ≤ G)
    (hwG : ∀ y, |w y| ≤ G * (1 + ω y)) :
    ContinuousOn (fun t => ∫ y, w y * ‖p t y‖ ^ 2 ∂ν) J := by
  let f := fun s y => w y * ‖p s y‖ ^ 2
  have hf (s : ℝ) (hs : s ∈ J) : AEStronglyMeasurable (f s) ν :=
    hw.aestronglyMeasurable.mul ((hpm s hs).norm.pow 2)
  have hb (s : ℝ) : ∀ᵐ y ∂ν, |f s y| ≤ G * density (ω y) (u s y) (v s y) :=
    Eventually.of_forall fun y => weighted_sq_le (hwG y) (hpb s y)
  intro t ht
  refine Regularity.tendsto_integral_of_L1 (f := f) ht
    (fun s hs => integrable_observable (h.domain s hs) le_rfl (hf s hs) (hb s))
    (tendsto_L1 h hω hmω le_rfl ht hG hf ?_ (Eventually.of_forall hb))
  filter_upwards [hpc] with y hy
  exact continuousWithinAt_const.mul ((hy t ht).norm.pow 2)

end Regularity

namespace IsSolution
open Regularity

theorem continuousOn_weighted_xsq (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) {w : Y → ℝ} (hw : Measurable w)
    {G : ℝ} (hG : 0 ≤ G) (hwG : ∀ y, |w y| ≤ G * (1 + ω y)) :
    ContinuousOn (fun t => ∫ y, w y * ‖ω y • u t y‖ ^ 2 ∂ν) J :=
  continuousOn_weighted_sq (p := fun t y => ω y • u t y) h hω hmω
    (fun s hs => hmω.aestronglyMeasurable.smul (h.domain s hs).measU)
    ((continuous_xv h).mono fun _ hy => hy.1)
    (fun _ _ => le_add_of_nonneg_right (sq_nonneg _)) hw hG hwG

theorem continuousOn_weighted_vsq (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) {w : Y → ℝ} (hw : Measurable w)
    {G : ℝ} (hG : 0 ≤ G) (hwG : ∀ y, |w y| ≤ G * (1 + ω y)) :
    ContinuousOn (fun t => ∫ y, w y * ‖v t y‖ ^ 2 ∂ν) J :=
  continuousOn_weighted_sq h hω hmω
    (fun s hs => (h.domain s hs).measV)
    ((continuous_xv h).mono fun _ hy => hy.2)
    (fun _ _ => le_add_of_nonneg_left (sq_nonneg _)) hw hG hwG

end IsSolution
end Damping.Local
