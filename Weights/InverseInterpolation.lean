module

public import Weights.InverseVariation

@[expose] public section

/-!
# Interpolation of the tail bound with unweighted smoothness

The estimate is uniform over bounded linear observations, such as
evaluation of a sequence at a single coordinate. A uniform bound
of order θ² on the observation gives a bound of order θ on its
derivative by taking a step of size ρθ. This avoids differentiating
a supremum or solving a weighted implicit equation.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Filter Metric
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {L : F →L[ℝ] G} {p q : E} {r C H θ : ℝ}

def interpolationCost (r C H : ℝ) := (2*C + H*r^2)/r

theorem interpolate_derivative (hr : 0 < r) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hf : ∀ x ∈ closedBall p (2*r), ContDiffAt ℝ 2 f x)
    (hd : ∀ x ∈ closedBall p (2*r), ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H)
    (hL : ∀ y, ‖L y‖ ≤ ‖y‖) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hs : ∀ x ∈ closedBall p (2*r), ‖L (f x)‖ ≤ C*θ^2)
    (hq : q ∈ closedBall p r) :
    ‖L.comp (fderiv ℝ f q)‖ ≤ interpolationCost r C H * θ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold interpolationCost; positivity) ?_
  intro v hv
  let t := r*θ
  let x := q + t • v
  have ht : 0 < t := mul_pos hr hθ
  have ht' : t ≤ r := mul_le_of_le_one_right hr.le hθ'
  have hsub : closedBall q t ⊆ closedBall p (2*r) := by
    intro z hz
    rw [mem_closedBall] at hz hq ⊢
    exact (dist_triangle z q p).trans (by linarith only [hz,ht',hq])
  have hx : ‖x-q‖ = t := by rw [show x = q + t • v by rfl,add_sub_cancel_left,
    norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos ht]

  have hx' : x ∈ closedBall q t := by rw [mem_closedBall,dist_eq_norm,hx]
  have hq' : q ∈ closedBall q t := mem_closedBall_self ht.le
  have he := Variation.of_smooth (f := f) (g := f) (η := 0) (δ := H*t)
    (fun z hz => hf z (hsub hz)) (fun z hz => hd z (hsub hz))
    (show ‖q-q‖ ≤ t by simpa using ht.le) hx.le (by simp) (by simp)
  have herr := (hL _).trans he.bound
  rw [hx,map_sub,map_sub,show x-q = t • v by unfold x; abel,map_smul,map_smul] at herr
  rw [ContinuousLinearMap.comp_apply,← mul_le_mul_iff_right₀ ht,
    ← show ‖t • L (fderiv ℝ f q v)‖ = t * ‖L (fderiv ℝ f q v)‖ by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]]
  rw [norm_sub_rev] at herr
  refine (norm_le_norm_sub_add _ (L (f x)-L (f q))).trans
    ((add_le_add herr ((norm_sub_le ..).trans
      (add_le_add (hs x (hsub hx')) (hs q (hsub hq'))))).trans_eq ?_)
  unfold interpolationCost t
  field_simp
  ring

theorem interpolate_change (hr : 0 < r) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hf : ∀ x ∈ closedBall p (2*r), ContDiffAt ℝ 2 f x)
    (hd : ∀ x ∈ closedBall p (2*r), ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H)
    (hL : ∀ y, ‖L y‖ ≤ ‖y‖) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hs : ∀ x ∈ closedBall p (2*r), ‖L (f x)‖ ≤ C*θ^2)
    {x y : E} (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    ‖L (f x) - L (f y)‖ ≤ interpolationCost r C H * θ * ‖x-y‖ := by
  have hD : ∀ q ∈ closedBall p r,
      HasFDerivAt (L ∘ f) (L.comp (fderiv ℝ f q)) q := by
    intro q hq
    exact L.hasFDerivAt.comp q ((hf _ (closedBall_subset_closedBall
      (show r ≤ 2*r by linarith) hq)).differentiableAt (by decide)).hasFDerivAt
  exact (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (hD q hq).differentiableAt)
    (fun q hq => by rw [(hD q hq).fderiv]; exact
      interpolate_derivative hr hC hH hf hd hL hθ hθ' hs hq) hy hx

end Kirchhoff.Weights.Inverse
