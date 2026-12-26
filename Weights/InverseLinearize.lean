module

public import Weights.InverseFrames
public import Weights.InverseVariation

@[expose] public section

/-!
# Two-point linearization at a third, ideal base point

The full damped step and its ideal comparison may differ. External
coordinates on a return are homogeneous, so the deviation of each
matrix derivative is multiplied by the size of an external pair.
The bounds are taken at the source, and no small lower bound on
the external exponential weight is needed.
-/

noncomputable section

namespace Kirchhoff.Weights.Inverse

open Cascade.UniformInverse Filter
open scoped Topology

variable {J : Type*} [Fintype J]

abbrev Transfer := Plane →L[ℝ] Plane

/-- Differential comparisons for one exterior coordinate j. D is the
derivative of the ideal matrix at p. T is the possibly perturbed
matrix with the passive pairs and the full energy held fixed. -/
structure TransferBounds (f : Space J → Space J) (A : Operator J) (x y p : Space J)
    (j : J) (T : Space J → Transfer) (T₀ : Transfer) (D : Space J →L[ℝ] Transfer)
    (H δ : ℝ) : Prop where
  ideal : ∀ v, A v j = T₀ (v j) + D v (p j)
  atX : f x j = T x (x j)
  atY : f y j = T y (y j)
  matrix : ‖T y - T₀‖ ≤ δ
  deriv : ‖D‖ ≤ H
  variation : Variation T x y D δ

variable {f : Space J → Space J} {A : Operator J} {x y p : Space J} {j : J}
    {T : Space J → Transfer} {T₀ : Transfer} {D : Space J →L[ℝ] Transfer}
    {H δ σ : ℝ}

theorem TransferBounds.of_ideal {F : Space J → Space J} {U : Space J → Transfer}
    (hF : DifferentiableAt ℝ F p) (hU : DifferentiableAt ℝ U p)
    (h : ∀ᶠ z in 𝓝 p, F z j = U z (z j))
    (hx : f x j = T x (x j)) (hy : f y j = T y (y j))
    (hT : ‖T y - U p‖ ≤ δ) (hd : ‖fderiv ℝ U p‖ ≤ H)
    (hs : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ T z)
    (hc : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ T z - fderiv ℝ U p‖ ≤ δ) :
    TransferBounds f (fderiv ℝ F p) x y p j T (U p) (fderiv ℝ U p) H δ :=
  ⟨Cascade.Residual.row_derivative hF hU h,hx,hy,hT,hd,Variation.of_derivative hs hc⟩

theorem transfer_sub (U V : Transfer) (z : Plane) : (U-V) z = U z - V z := rfl

theorem TransferBounds.identity (h : TransferBounds f A x y p j T T₀ D H δ) :
    (f y - f x - A (y-x)) j =
      (T y - T₀) (y j - x j) + (T y - T x - D (y-x)) (x j) +
      D (y-x) (x j - p j) := by
  simp only [Pi.sub_apply,h.atX,h.atY,h.ideal,transfer_sub,map_sub]
  abel_nf

/-- Both terms of the exterior estimate are retained. -/
theorem TransferBounds.bound (h : TransferBounds f A x y p j T T₀ D H δ)
    (hx : ‖x j‖ ≤ H * σ) (hp : ‖x j - p j‖ ≤ δ * σ) :
    ‖(f y - f x - A (y-x)) j‖ ≤
      δ * ‖y j-x j‖ + 2 * H * δ * σ * ‖y-x‖ := by
  have hder := h.variation.bound
  have hd := ((D.le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right h.deriv (norm_nonneg _)))
  rw [h.identity]
  have hop {U : Transfer} {z : Plane} {b c : ℝ} (hU : ‖U‖ ≤ b) (hz : ‖z‖ ≤ c) :
      ‖U z‖ ≤ b * c :=
    (U.le_opNorm _).trans (mul_le_mul hU hz (norm_nonneg _) ((norm_nonneg _).trans hU))
  refine ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (hop h.matrix le_rfl) (hop hder hx)))
    (hop hd hp))).trans_eq ?_
  ring

/-- Ordinary differential control on all steps, with transfer control
at external rows whenever the spatial scale is strictly below one. -/
structure LocalComparison (f : Space J → Space J) (A : Operator J) (x y p : Space J)
    (s : J → ℝ) (H δ : ℝ) : Prop where
  variation : Variation f x y A δ
  exterior : ∀ j, s j < 1 →
    ‖x j‖ ≤ H * s j ∧ ‖x j-p j‖ ≤ δ * s j ∧
    ∃ T T₀ D, TransferBounds f A x y p j T T₀ D H δ

variable {s : J → ℝ} {r : ℝ}

/-- One estimate for each weighted slot of a step, including the
flight for which every spatial factor is one. -/
theorem LocalComparison.linearize (h : LocalComparison f A x y p s H δ)
    (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hs : ∀ j, 0 < s j ∧ s j ≤ 1) (hr : 0 ≤ r)
    (hy : ∀ j, ‖y j - x j‖ ≤ s j * r) (j : J) :
    ‖(f y - f x - A (y-x)) j‖ ≤ s j * ((1 + 2*H) * δ * r) := by
  have hxy : ‖y-x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    exact (hy i).trans (mul_le_of_le_one_left hr (hs i).2)
  rcases (hs j).2.eq_or_lt with hj|hj
  · have hfull := h.variation.bound
    rw [hj,one_mul]
    exact ((norm_le_pi_norm _ j).trans hfull).trans
      (mul_le_mul (le_mul_of_one_le_left hδ (by linarith)) hxy (norm_nonneg _)
        (by positivity))
  · obtain ⟨hx,hp,T,T₀,D,hT⟩ := h.exterior j hj
    have hp' := (hs j).1
    refine (hT.bound hx hp).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (hy j) hδ)
      (mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2 * H * δ * s j by positivity))).trans_eq ?_)
    ring

end Kirchhoff.Weights.Inverse
