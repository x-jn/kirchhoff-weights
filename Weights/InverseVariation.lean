module

public import Kirchhoff.Cascade.ChartResidual

@[expose] public section

/-!
# Mixed differences of an actual and an ideal stopped map

Derivative estimates are only required for the comparison map. This
allows a proof by differences of four trajectories, with the physical
maps known at the two trial inputs. When the actual map has derivative
control it can itself serve as the comparison map.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x y : E} {A : E →L[ℝ] F} {δ : ℝ}

def Variation (f : E → F) (x y : E) (A : E →L[ℝ] F) (δ : ℝ) : Prop :=
  ∃ (g : E → F) (ε η : ℝ), ε+η ≤ δ ∧
    (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ g z) ∧
    (∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - A‖ ≤ ε) ∧
    ‖(f y-f x)-(g y-g x)‖ ≤ η * ‖y-x‖

theorem Variation.of_derivative
    (hs : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hc : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - A‖ ≤ δ) :
    Variation f x y A δ :=
  ⟨f,δ,0,by simp,hs,hc,by simp⟩

theorem Variation.bound (h : Variation f x y A δ) :
    ‖f y-f x-A (y-x)‖ ≤ δ * ‖y-x‖ := by
  obtain ⟨g,ε,η,he,hs,hc,hm⟩ := h
  have hg : ‖g y-g x-A (y-x)‖ ≤ ε * ‖y-x‖ :=
    (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' hs hc
      (left_mem_segment ..) (right_mem_segment ..)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g y-g x) _).trans
  apply (add_le_add hm hg).trans
  rw [← add_mul,add_comm η]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

/-- The comparison can be made on one ordinary ball containing both
active trial inputs. The linearization point is its center. -/
theorem Variation.of_smooth {p : E} {r H η : ℝ}
    (hg : ∀ z ∈ Metric.closedBall p r, ContDiffAt ℝ 2 g z)
    (hH : ∀ z ∈ Metric.closedBall p r, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ H)
    (hx : ‖x-p‖ ≤ r) (hy : ‖y-p‖ ≤ r)
    (hm : ‖(f y-f x)-(g y-g x)‖ ≤ η * ‖y-x‖) (hδ : H*r+η ≤ δ) :
    Variation f x y (fderiv ℝ g p) δ := by
  have hx' : x ∈ Metric.closedBall p r := by rwa [Metric.mem_closedBall,dist_eq_norm]
  have hy' : y ∈ Metric.closedBall p r := by rwa [Metric.mem_closedBall,dist_eq_norm]
  have hp : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self ((norm_nonneg _).trans hx)
  have hseg := (convex_closedBall p r).segment_subset hx' hy'
  have hd : ∀ z ∈ Metric.closedBall p r, DifferentiableAt ℝ (fderiv ℝ g) z :=
    fun z hz => ((hg z hz).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  refine ⟨g,H*r,η,hδ,fun z hz => (hg z (hseg hz)).differentiableAt (by decide),?_,hm⟩
  intro z hz
  have hz' := hseg hz
  apply ((convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le hd hH hp hz').trans
  rw [Metric.mem_closedBall,dist_eq_norm] at hz'
  exact mul_le_mul_of_nonneg_left hz' ((norm_nonneg (fderiv ℝ (fderiv ℝ g) p)).trans (hH p hp))

end Kirchhoff.Weights.Inverse
