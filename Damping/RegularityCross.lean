module

public import Damping.RegularityWeighted
public import Damping.ModalBounds

@[expose] public section

/-!
# Differentiating the high-frequency mixed energy

The ratio of damping to frequency only occurs on the set of frequencies
at least one. The derivative bound uses only linear damping growth and a
continuous coefficient, so it applies without differentiating that coefficient.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a G : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

namespace Regularity

private theorem cross_bound {r z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z)
    (hG : 0 ≤ G) (hzG : z ≤ G * (1 + r)) (x y : E) :
    |z / r * ⟪r • x, y⟫| ≤ G * density r x y := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hq : z / r ≤ 2 * G := Modal.ratio_bound hr hG hzG
  rw [abs_mul, abs_of_nonneg (div_nonneg hz hr'.le)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity : 0 ≤ ‖r • x‖ ^ 2 + ‖y‖ ^ 2)
      (le_add_of_nonneg_right hr'.le)) hG)
  linarith only [mul_le_mul_of_nonneg_right hq (abs_nonneg ⟪r • x, y⟫),
    mul_le_mul_of_nonneg_left (inner_bound (r • x) y) hG]

private theorem crossSlope_bound {r z c : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z)
    (hG : 0 ≤ G) (hzG : z ≤ G * (1 + r)) (x y : E) :
    |Modal.crossSlope z (z / r) c (r • x) y| ≤
      (G + |c| * G + 2 * G * G) * density r x y := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hq : z / r ≤ 2 * G := Modal.ratio_bound hr hG hzG
  have hq' : 0 ≤ z / r := div_nonneg hz hr'.le
  have hz' : |z| ≤ G * (1 + r) := by rwa [abs_of_nonneg hz]
  have hx : |z * ‖r • x‖ ^ 2| ≤ G * density r x y :=
    weighted_sq_le hz' (le_add_of_nonneg_right (sq_nonneg _))
  have hy : |z * ‖y‖ ^ 2| ≤ G * density r x y :=
    weighted_sq_le hz' (le_add_of_nonneg_left (sq_nonneg _))
  have hxy : |2 * z * (z / r) * ⟪r • x, y⟫| ≤ 2 * G * G * density r x y := by
    calc
      _ = z / r * (z * (2 * |⟪r • x, y⟫|)) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * z * (z / r))]
        ring
      _ ≤ 2 * G * (G * (1 + r) * (‖r • x‖ ^ 2 + ‖y‖ ^ 2)) :=
        mul_le_mul hq (mul_le_mul hzG (inner_bound _ _) (by positivity)
          (by positivity)) (by positivity) (by positivity)
      _ = _ := by unfold density; ring
  unfold Modal.crossSlope
  refine (abs_sub _ _).trans (le_trans (add_le_add (abs_sub _ _) hxy) ?_)
  rw [show z * c * ‖r • x‖ ^ 2 = c * (z * ‖r • x‖ ^ 2) by ring, abs_mul c]
  linarith only [hy, mul_le_mul_of_nonneg_left hx (abs_nonneg c)]

private theorem deriv_cross {r z : ℝ} {c : ℝ → ℝ} {p q : ℝ → E} {t : ℝ}
    (hr : r ≠ 0) (hu : HasDerivWithinAt p (r • q t) J t)
    (hv : HasDerivWithinAt q ((-(r * c t)) • p t - (2 * z) • q t) J t) :
    HasDerivWithinAt (fun s => z / r * ⟪p s, q s⟫)
      (Modal.crossSlope z (z / r) (c t) (p t) (q t)) J t := by
  have h := (hu.inner ℝ hv).const_mul (z / r)
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  convert h using 1
  unfold Modal.crossSlope
  field_simp
  ring

end Regularity

namespace IsSolution
open Regularity

variable (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0))
include h hJ hω hmω hg hmg hG hgG hm

private theorem cross_pair :
    ContinuousOn (fun s => ∫ y in {y | 1 ≤ ω y},
      Modal.crossSlope (g y) (g y / ω y) (m (strain ν ω (u s))) (ω y • u s y) (v s y) ∂ν) J ∧
    ∀ t ∈ J, HasDerivWithinAt
      (fun s => ∫ y in {y | 1 ≤ ω y}, g y / ω y * ⟪ω y • u s y, v s y⟫ ∂ν)
      (∫ y in {y | 1 ≤ ω y}, Modal.crossSlope (g y) (g y / ω y) (m (strain ν ω (u t)))
        (ω y • u t y) (v t y) ∂ν) J t := by
  let μ := ν.restrict {y | 1 ≤ ω y}
  let c := fun s => m (strain ν ω (u s))
  let x := fun s y => ω y • u s y
  let q := fun y => g y / ω y
  let f := fun s y => q y * ⟪x s y, v s y⟫
  let d := fun s y => Modal.crossSlope (g y) (q y) (c s) (x s y) (v s y)
  let C := fun s => G + |c s| * G + 2 * G * G
  have hc : ContinuousOn c J := h.continuousOn_coefficient hJ hω hmω hm
  have hμ : μ ≤ ν := Measure.restrict_le_self
  have hhigh : ∀ᵐ y ∂μ, 1 ≤ ω y := ae_restrict_mem (measurableSet_le measurable_const hmω)
  have hxm (s : ℝ) (hs : s ∈ J) : AEStronglyMeasurable (x s) μ :=
    (hmω.aestronglyMeasurable.smul (h.domain s hs).measU).mono_measure hμ
  have hvm (s : ℝ) (hs : s ∈ J) : AEStronglyMeasurable (v s) μ :=
    (h.domain s hs).measV.mono_measure hμ
  have hgm : AEStronglyMeasurable g μ := hmg.aestronglyMeasurable
  have hqm : AEStronglyMeasurable q μ := (hmg.div hmω).aestronglyMeasurable
  have hdm (s : ℝ) (hs : s ∈ J) : AEStronglyMeasurable (d s) μ := by
    have hx := hxm s hs
    have hv := hvm s hs
    unfold d Modal.crossSlope
    exact ((hgm.mul (hv.norm.pow 2)).sub
      ((hgm.mul aestronglyMeasurable_const).mul (hx.norm.pow 2))).sub
      (((aestronglyMeasurable_const.mul hgm).mul hqm).mul (hx.inner hv))
  have hdc : ∀ᵐ y ∂μ, ContinuousOn (fun s => d s y) J := by
    filter_upwards [ae_mono hμ (continuous_xv h)] with y hy
    exact ((continuousOn_const.mul (hy.2.norm.pow 2)).sub
      ((continuousOn_const.mul hc).mul (hy.1.norm.pow 2))).sub
      (continuousOn_const.mul (hy.1.inner hy.2))
  have hb (s : ℝ) (_ : s ∈ J) : ∀ᵐ y ∂μ, |d s y| ≤ C s * density (ω y) (u s y) (v s y) :=
    hhigh.mono fun y hy => crossSlope_bound (c := c s) hy (hg y) hG (hgG y) (u s y) (v s y)
  have hi (s : ℝ) (hs : s ∈ J) : Integrable (d s) μ :=
    integrable_observable (h.domain s hs) hμ (hdm s hs) (hb s hs)
  have hL (t : ℝ) (ht : t ∈ J) :
      Tendsto (fun s => ∫ y, |d s y - d t y| ∂μ) (𝓝[J] t) (𝓝 0) :=
    tendsto_L1_local (C := C) h hω hmω hμ hdm hdc
      ((continuousOn_const.add (hc.abs.mul continuousOn_const)).add continuousOn_const)
      (fun _ _ => by unfold C; positivity) hb ht
  refine ⟨fun t ht => Regularity.tendsto_integral_of_L1 ht hi (hL t ht), ?_⟩
  intro t ht
  refine Exchange.hasDerivWithinAt_integral (f := f) (g := d) hJ ?_ hi ?_ hdc ht (hL t ht)
  · intro s hs
    refine integrable_observable (C := G) (h.domain s hs) hμ
      (hqm.mul ((hxm s hs).inner (hvm s hs))) ?_
    exact hhigh.mono fun y hy => cross_bound hy (hg y) hG (hgG y) (u s y) (v s y)
  · filter_upwards [hhigh, ae_mono hμ h.modes] with y hy hym
    intro s hs
    exact deriv_cross (c := c) (p := fun s => x s y) (q := fun s => v s y)
      (zero_lt_one.trans_le hy).ne' ((hym.du s hs).const_smul (ω y)) (hym.dv s hs)

theorem continuousOn_crossSlope :
    ContinuousOn (fun s => ∫ y in {y | 1 ≤ ω y},
      Modal.crossSlope (g y) (g y / ω y) (m (strain ν ω (u s))) (ω y • u s y) (v s y) ∂ν) J :=
  (h.cross_pair hJ hω hmω hg hmg hG hgG hm).1

theorem hasDerivWithinAt_cross {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt
      (fun s => ∫ y in {y | 1 ≤ ω y}, g y / ω y * ⟪ω y • u s y, v s y⟫ ∂ν)
      (∫ y in {y | 1 ≤ ω y}, Modal.crossSlope (g y) (g y / ω y) (m (strain ν ω (u t)))
        (ω y • u t y) (v t y) ∂ν) J t :=
  (h.cross_pair hJ hω hmω hg hmg hG hgG hm).2 t ht

end IsSolution
end Damping.Local
