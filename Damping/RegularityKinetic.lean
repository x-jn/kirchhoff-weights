module

public import Damping.RegularityWeighted

@[expose] public section

/-!
# Derivative of the kinetic energy

Combining the strain rate with the damping term gives a formula valid up
to one-sided endpoints. No derivative of the Kirchhoff modulus appears.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a G : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

namespace Regularity

theorem kinetic_bound {r z c : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hzG : z ≤ G * (1 + r)) (x y : E) :
    |-c * (2 * r * ⟪r • x, y⟫) - 4 * (z * ‖y‖ ^ 2)| ≤
      (|c| + 4 * G) * density r x y := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4),
    add_mul, mul_assoc (4 : ℝ) G]
  apply add_le_add (mul_le_mul_of_nonneg_left (strain_bound hr x y) (abs_nonneg c))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact weighted_sq_le (by rwa [abs_of_nonneg hz]) (le_add_of_nonneg_left (sq_nonneg _))

theorem integrable_gvsq {p q : Y → E} (hd : InDomain ν ω p q)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hgG : ∀ y, g y ≤ G * (1 + ω y)) :
    Integrable (fun y => g y * ‖q y‖ ^ 2) ν := by
  refine integrable_observable (C := G) hd le_rfl
    (hmg.aestronglyMeasurable.mul (hd.measV.norm.pow 2)) (Eventually.of_forall fun y => ?_)
  exact weighted_sq_le ((abs_of_nonneg (hg y)).trans_le (hgG y))
    (le_add_of_nonneg_left (sq_nonneg _))

end Regularity

namespace IsSolution
open Regularity

theorem hasDerivWithinAt_kinetic (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    {G : ℝ} (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s => ∫ y, ‖v s y‖ ^ 2 ∂ν)
      (-m (strain ν ω (u t)) * strainRate ν ω (u t) (v t) -
        4 * ∫ y, g y * ‖v t y‖ ^ 2 ∂ν) J t := by
  let c := fun s => m (strain ν ω (u s))
  let P := fun s y => 2 * ω y * ⟪ω y • u s y, v s y⟫
  let Q := fun s y => g y * ‖v s y‖ ^ 2
  let d := fun s y => -c s * P s y - 4 * Q s y
  let C := fun s => |c s| + 4 * G
  have hc : ContinuousOn c J := h.continuousOn_coefficient hJ hω hmω hm
  have hP (s : ℝ) (hs : s ∈ J) : Integrable (P s) ν :=
    integrable_rate (h.domain s hs) hω hmω
  have hQ (s : ℝ) (hs : s ∈ J) : Integrable (Q s) ν :=
    integrable_gvsq (h.domain s hs) hg hmg hgG
  have hi (s : ℝ) (hs : s ∈ J) : Integrable (d s) ν :=
    ((hP s hs).const_mul (-c s)).sub ((hQ s hs).const_mul 4)
  have hdc : ∀ᵐ y ∂ν, ContinuousOn (fun s => d s y) J := by
    filter_upwards [continuous_xv h, continuous_rate h] with y hv hy
    exact (hc.neg.mul hy).sub (continuousOn_const.mul
      (continuousOn_const.mul (hv.2.norm.pow 2)))
  have he : (∫ y, d t y ∂ν) = -m (strain ν ω (u t)) * strainRate ν ω (u t) (v t) -
      4 * ∫ y, g y * ‖v t y‖ ^ 2 ∂ν := by
    dsimp only [d]
    rw [integral_sub ((hP t ht).const_mul (-c t)) ((hQ t ht).const_mul 4),
      integral_const_mul, integral_const_mul]
    rfl
  rw [← he]
  refine Exchange.hasDerivWithinAt_integral (f := fun s y => ‖v s y‖ ^ 2) (g := d)
    hJ (fun s hs => integrable_vsq (h.domain s hs) hω) hi ?_ hdc ht ?_
  · filter_upwards [h.modes] with y hy
    intro s hs
    convert (hy.dv s hs).norm_sq using 1
    dsimp only [d, P, Q, c]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (v s y) (u s y)]
    ring
  · refine tendsto_L1_local (C := C) h hω hmω le_rfl
      (fun s hs => (hi s hs).aestronglyMeasurable) hdc
      (hc.abs.add continuousOn_const) (fun s _ => by unfold C; positivity) ?_ ht
    exact fun s _ => Eventually.of_forall fun y =>
      kinetic_bound (hω y) (hg y) (hgG y) (u s y) (v s y)

end IsSolution
end Damping.Local
