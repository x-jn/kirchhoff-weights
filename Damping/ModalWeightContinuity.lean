module

public import Damping.ModalWeighted
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Strong continuity of the moving weighted coordinates

A time-independent integrable bound on the moment supplies a common
dominator for the squared graph distances. The null set for the
coordinatewise continuity comes from the spectral solution.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {φ m : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}
    {T k t : ℝ} {B : Y → ℝ}

/-- Squared distance between the high-frequency coordinates at two times,
using the weight at each respective time. -/
def momentDistance (ω g : Y → ℝ) (φ : ℝ → ℝ) (k : ℝ)
    (u v : ℝ → Y → E) (s t : ℝ) (y : Y) : ℝ :=
  ‖momentFactor ω g φ k s y • (ω y • u s y) -
    momentFactor ω g φ k t y • (ω y • u t y)‖ ^ 2 +
  ‖momentFactor ω g φ k s y • v s y - momentFactor ω g φ k t y • v t y‖ ^ 2

omit [InnerProductSpace ℝ E] in
private theorem distance_le (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  linarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

omit [MeasurableSpace Y] in
private theorem common_bound (s t : ℝ) (y : Y) (hω : 0 ≤ ω y)
    (hs : weightedMoment ω g φ k s (u s) (v s) y ≤ B y)
    (ht : weightedMoment ω g φ k t (u t) (v t) y ≤ B y) :
    ‖momentDistance ω g φ k u v s t y‖ ≤ 4 * B y := by
  rw [← moment_squares _ _ _ _ _ hω] at hs
  rw [← moment_squares _ _ _ _ _ hω] at ht
  let X := fun r => momentFactor ω g φ k r y • (ω y • u r y)
  let V := fun r => momentFactor ω g φ k r y • v r y
  change ‖‖X s - X t‖ ^ 2 + ‖V s - V t‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  change ‖X s‖ ^ 2 + ‖V s‖ ^ 2 ≤ _ at hs
  change ‖X t‖ ^ 2 + ‖V t‖ ^ 2 ≤ _ at ht
  linarith only [hs, ht, distance_le (X s) (X t), distance_le (V s) (V t)]

private theorem measurable_distance (hω : Measurable ω) (hg : Measurable g)
    (hφ : MonotoneOn φ (Ici 1)) {s t : ℝ}
    (hs : Local.InDomain ν ω (u s) (v s)) (ht : Local.InDomain ν ω (u t) (v t)) :
    AEStronglyMeasurable (momentDistance ω g φ k u v s t) (ν.restrict {y | 1 ≤ ω y}) := by
  have hm (r : ℝ) : AEStronglyMeasurable (momentFactor ω g φ k r) (ν.restrict {y | 1 ≤ ω y}) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (measurable_moment_weight hω hg hφ k r)
  have hx := (hm s).smul (hω.aestronglyMeasurable.smul hs.measU.restrict)
  have hy := (hm t).smul (hω.aestronglyMeasurable.smul ht.measU.restrict)
  have hv := (hm s).smul hs.measV.restrict
  have hw := (hm t).smul ht.measV.restrict
  exact ((hx.sub hy).norm.pow 2).add ((hv.sub hw).norm.pow 2)

omit [MeasurableSpace Y] in
private theorem tendsto_distance (y : Y) (hs : ContinuousWithinAt (fun r => u r y) (Icc 0 T) t)
    (ht : ContinuousWithinAt (fun r => v r y) (Icc 0 T) t) :
    Tendsto (fun r => momentDistance ω g φ k u v r t y) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hm : Continuous (fun r => momentFactor ω g φ k r y) :=
    Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)).rexp)
  let X := fun r => momentFactor ω g φ k r y • (ω y • u r y)
  let V := fun r => momentFactor ω g φ k r y • v r y
  have hx : ContinuousWithinAt X (Icc 0 T) t :=
    hm.continuousWithinAt.smul (continuousWithinAt_const.smul hs)
  have hv : ContinuousWithinAt V (Icc 0 T) t := hm.continuousWithinAt.smul ht
  simpa [momentDistance, X, V] using!
    (((hx.tendsto.sub_const (X t)).norm.pow 2).add ((hv.tendsto.sub_const (V t)).norm.pow 2))

/-- The squared distance is integrable for each pair of times. -/
theorem integrable_moment_distance (hs : Local.IsSolution ν ω g m J 0 u₀ v₀ u v)
    (hsub : Icc 0 T ⊆ J) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hmg : Measurable g) (hφ : MonotoneOn φ (Ici 1))
    (hi : IntegrableOn B {y | 1 ≤ ω y} ν)
    (hb : ∀ᵐ y ∂ν.restrict {y | 1 ≤ ω y}, ∀ s ∈ Icc 0 T,
      weightedMoment ω g φ k s (u s) (v s) y ≤ B y)
    {s : ℝ} (hrs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntegrableOn (momentDistance ω g φ k u v s t) {y | 1 ≤ ω y} ν :=
  (Integrable.const_mul hi 4).mono'
    (measurable_distance hmω hmg hφ (hs.domain s (hsub hrs)) (hs.domain t (hsub ht)))
    (hb.mono fun y hy => common_bound s t y (hω y) (hy s hrs) (hy t ht))

/-- Continuity with respect to the actual evolving multiplier. -/
theorem continuous_moment (hs : Local.IsSolution ν ω g m J 0 u₀ v₀ u v)
    (hsub : Icc 0 T ⊆ J) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hmg : Measurable g) (hφ : MonotoneOn φ (Ici 1))
    (hi : IntegrableOn B {y | 1 ≤ ω y} ν)
    (hb : ∀ᵐ y ∂ν.restrict {y | 1 ≤ ω y}, ∀ s ∈ Icc 0 T,
      weightedMoment ω g φ k s (u s) (v s) y ≤ B y)
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun r => ∫ y in {y | 1 ≤ ω y}, momentDistance ω g φ k u v r t y ∂ν)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  let D := fun s => momentDistance ω g φ k u v s t
  have hlim : Tendsto (fun s => ∫ y in {y | 1 ≤ ω y}, D s y ∂ν)
      (𝓝[Icc 0 T] t) (𝓝 (∫ _y in {y | 1 ≤ ω y}, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := D) (fun y => 4 * B y)
      ?_ ?_ (Integrable.const_mul hi 4) ?_
    · filter_upwards [self_mem_nhdsWithin] with s h
      exact measurable_distance hmω hmg hφ (hs.domain s (hsub h)) (hs.domain t (hsub ht))
    · filter_upwards [self_mem_nhdsWithin] with s h
      exact hb.mono fun y hy => common_bound s t y (hω y) (hy s h) (hy t ht)
    · filter_upwards [ae_restrict_of_ae hs.modes] with y hy
      exact tendsto_distance y ((hy.du t (hsub ht)).continuousWithinAt.mono hsub)
        ((hy.dv t (hsub ht)).continuousWithinAt.mono hsub)
  simpa only [integral_zero] using! hlim

end Damping.Modal
