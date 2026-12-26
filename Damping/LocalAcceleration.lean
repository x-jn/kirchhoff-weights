module

public import Damping.LocalStrong
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
# Time regularity in the negative quarter-power scale

For damping dominated by a constant times one plus frequency, the
acceleration is continuous in the dual of the velocity graph space.
This also recovers the full equation as an identity of Hilbert curves.
-/

noncomputable section
open Set MeasureTheory
namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- The isometric multiplier for the dual of the velocity graph space. -/
def minusQuarter (r : ℝ) : ℝ := (Real.sqrt (1 + r))⁻¹

private theorem minusQuarter_bound {r d B : ℝ} (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hB : d ≤ B * (1 + r)) :
    (minusQuarter r * d) ^ 2 ≤ B ^ 2 * (1 + r) := by
  have hs : 0 < 1 + r := by positivity
  rw [minusQuarter, mul_pow, inv_pow, Real.sq_sqrt hs.le, inv_mul_le_iff₀ hs]
  exact (pow_le_pow_left₀ hd hB 2).trans_eq (by ring)

namespace IsSolution

theorem velocity_derivative (h : IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) {G : ℝ} (hgrowth : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) :
    ∃ V A : ℝ → Lp E 2 ν, ContinuousOn V J ∧ ContinuousOn A J ∧
      ∀ t ∈ J, ⇑(V t) =ᵐ[ν] (fun y => minusQuarter (ω y) • v t y) ∧
        ⇑(A t) =ᵐ[ν] (fun y => minusQuarter (ω y) •
          ((-(ω y * m (strain ν ω (u t)))) • (ω y • u t y) - (2 * g y) • v t y)) ∧
        HasDerivWithinAt V (A t) J t := by
  let p := fun y => minusQuarter (ω y)
  have hp : Measurable p := (measurable_const.add hmω :
    Measurable (fun y => 1 + ω y)).sqrt.inv
  have hpb (y : Y) : p y ^ 2 ≤ 1 * (1 + ω y) := by
    have h1 : 1 ≤ 1 * (1 + ω y) := by rw [one_mul]; exact le_add_of_nonneg_right (hω y)
    simpa only [mul_one, one_pow] using minusQuarter_bound (hω y) zero_le_one h1
  obtain ⟨V, hV, hcV⟩ := h.continuous_velocity hω hmω hp zero_le_one hpb
  have hbg (y : Y) : (p y * (2 * g y)) ^ 2 ≤ (2 * G) ^ 2 * (1 + ω y) := by
    apply minusQuarter_bound (hω y) (mul_nonneg zero_le_two (hg y))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgrowth y) zero_le_two
  obtain ⟨Z, hZ, hcZ⟩ := h.continuous_velocity hω hmω
    (hp.mul (hmg.const_mul 2)) (sq_nonneg (2 * G)) hbg
  have hbX (y : Y) (x z : E) :
      ‖(p y * ω y) • (ω y • x)‖ ^ 2 ≤ 1 * (‖x‖ ^ 2 + density (ω y) x z) := by
    have hy := hω y
    have hω' : ω y ≤ 1 * (1 + ω y) := by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one
    have hb : (p y * ω y) ^ 2 ≤ 1 + ω y := by
      simpa only [one_pow, one_mul] using minusQuarter_bound hy hy hω'
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_mul]
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact mul_le_mul hb (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by positivity)
  obtain ⟨X, hX, hcX⟩ := h.continuous_observation hω hmω
    (fun y x _ => (p y * ω y) • (ω y • x))
    (fun t ht => (hp.mul hmω).aestronglyMeasurable.smul
      (hmω.aestronglyMeasurable.smul (h.domain t ht).measU))
    (fun _ _ _ _ _ => by rw [smul_sub, smul_sub]) hbX
  let c := fun t => m (strain ν ω (u t))
  have hc : ContinuousOn c J := h.continuousOn_coefficient hJ hω hmω hm
  let F := fun t y => p y • ((-(ω y * c t)) • (ω y • u t y) - (2 * g y) • v t y)
  let A := fun t => (-c t) • X t - Z t
  have hcA : ContinuousOn A J := (hc.neg.smul hcX).sub hcZ
  have hA (t : ℝ) (ht : t ∈ J) : ⇑(A t) =ᵐ[ν] F t := by
    unfold A
    filter_upwards [Lp.coeFn_sub ((-c t) • X t) (Z t),
      Lp.coeFn_smul (-c t) (X t), hX t ht, hZ t ht] with y h1 h2 h3 h4
    simp only [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, F, Pi.mul_apply, smul_sub, smul_smul]
    rw [show -c t * (p y * ω y * ω y) = p y * (-(ω y * c t) * ω y) by ring]
  have hd : ∀ᵐ y ∂ν, ∀ t ∈ J, HasDerivWithinAt (fun r => p y • v r y) (F t y) J t := by
    filter_upwards [h.modes] with y hy
    exact fun t ht => (hy.dv t ht).const_smul (p y)
  have hcF : ∀ᵐ y ∂ν, ContinuousOn (fun t => F t y) J := by
    filter_upwards [h.modes] with y hy
    have hu := HasDerivWithinAt.continuousOn hy.du
    have hv := HasDerivWithinAt.continuousOn hy.dv
    exact continuousOn_const.smul (((continuousOn_const.mul hc).neg.smul
      (continuousOn_const.smul hu)).sub (continuousOn_const.smul hv))
  have hdV := Lift.hasDerivWithinAt_L2 hJ hV hA hcA hd hcF
  exact ⟨V, A, hcV, hcA, fun t ht => ⟨hV t ht, hA t ht, hdV t ht⟩⟩

end IsSolution
end Damping.Local
