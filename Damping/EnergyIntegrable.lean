module

public import Damping.EnergyDefs

@[expose] public section

/-!
# Integrability of the terms in the energy identities

The graph density dominates the energy and all products used below,
including the derivative of the boundary term at high frequencies. In
particular every real-valued integral in the balance estimates is finite.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y}
  {ω g : Y → ℝ} {u v : Y → E} {G : ℝ}

section Products

variable (h : Local.InDomain ν ω u v) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)

include h hω hmω

/-- An undamped energy profile with unit coefficient. -/
theorem integrable_sum :
    Integrable (fun y => ‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2) ν := by
  refine h.weighted.mono' (((hmω.aestronglyMeasurable.smul h.measU).norm.pow 2).add
    (h.measV.norm.pow 2)) (Eventually.of_forall fun y => ?_)
  change ‖‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hω y))

theorem integrable_xsq :
    Integrable (fun y => ‖ω y • u y‖ ^ 2) ν := by
  refine (integrable_sum h hω hmω).mono'
    ((hmω.aestronglyMeasurable.smul h.measU).norm.pow 2) (Eventually.of_forall fun y => ?_)
  change ‖‖ω y • u y‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem integrable_vsq :
    Integrable (fun y => ‖v y‖ ^ 2) ν := by
  refine (integrable_sum h hω hmω).mono' (h.measV.norm.pow 2)
    (Eventually.of_forall fun y => ?_)
  change ‖‖v y‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem integrable_energy (c : ℝ) :
    Integrable (fun y => Modal.energy c (ω y • u y) (v y)) ν :=
  (integrable_vsq h hω hmω).add ((integrable_xsq h hω hmω).const_mul c)

theorem integral_energy (c : ℝ) :
    (∫ y, Modal.energy c (ω y • u y) (v y) ∂ν) =
      (∫ y, ‖v y‖ ^ 2 ∂ν) + c * Local.strain ν ω u := by
  unfold Modal.energy Local.strain
  rw [integral_add (integrable_vsq h hω hmω) ((integrable_xsq h hω hmω).const_mul c),
    integral_const_mul]

variable (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hgG : ∀ y, g y ≤ G * (1 + ω y))
include hg hmg hgG

omit hω in
theorem integrable_gxsq :
    Integrable (fun y => g y * ‖ω y • u y‖ ^ 2) ν := by
  refine (h.weighted.const_mul G).mono' (hmg.aestronglyMeasurable.mul
    ((hmω.aestronglyMeasurable.smul h.measU).norm.pow 2)) (Eventually.of_forall fun y => ?_)
  change ‖g y * ‖ω y • u y‖ ^ 2‖ ≤ G * Local.density (ω y) (u y) (v y)
  rw [Real.norm_of_nonneg (mul_nonneg (hg y) (sq_nonneg _)), Local.density, ← mul_assoc]
  exact mul_le_mul (hgG y) (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    ((hg y).trans (hgG y))

omit hω hmω in
theorem integrable_gvsq :
    Integrable (fun y => g y * ‖v y‖ ^ 2) ν := by
  refine (h.weighted.const_mul G).mono' (hmg.aestronglyMeasurable.mul
    (h.measV.norm.pow 2)) (Eventually.of_forall fun y => ?_)
  change ‖g y * ‖v y‖ ^ 2‖ ≤ G * Local.density (ω y) (u y) (v y)
  rw [Real.norm_of_nonneg (mul_nonneg (hg y) (sq_nonneg _)), Local.density, ← mul_assoc]
  exact mul_le_mul (hgG y) (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    ((hg y).trans (hgG y))

omit hω in
theorem integrable_genergy (c : ℝ) :
    Integrable (fun y => g y * Modal.energy c (ω y • u y) (v y)) ν := by
  refine ((integrable_gvsq h hg hmg hgG).add
    ((integrable_gxsq h hmω hg hmg hgG).const_mul c)).congr (Eventually.of_forall fun y => ?_)
  dsimp only [Modal.energy, Pi.add_apply]
  ring

omit hω in
theorem dissipation_eq (c : ℝ) :
    dissipation ν ω g c u v =
      (∫ y in {y | 1 ≤ ω y}, g y * ‖v y‖ ^ 2 ∂ν) +
        c * (∫ y in {y | 1 ≤ ω y}, g y * ‖ω y • u y‖ ^ 2 ∂ν) := by
  unfold dissipation
  rw [← integral_const_mul,
    ← integral_add (integrable_gvsq h hg hmg hgG).integrableOn
      ((integrable_gxsq h hmω hg hmg hgG).const_mul c).integrableOn]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by dsimp only [Modal.energy]; ring

end Products

/-- An elementary version of Young's inequality independent of the stiffness. -/
theorem abs_inner_le_sum (x z : E) : |⟪x, z⟫| ≤ ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  apply le_trans (abs_real_inner_le_norm x z)
  linarith only [sq_nonneg (‖x‖ - ‖z‖), sq_nonneg ‖x‖, sq_nonneg ‖z‖]

theorem measurable_mixed (h : Local.InDomain ν ω u v) (hmω : Measurable ω) :
    AEStronglyMeasurable (fun y => ⟪ω y • u y, v y⟫) ν :=
  (show Continuous (fun p : E × E => ⟪p.1, p.2⟫) from continuous_inner).comp_aestronglyMeasurable
    ((hmω.aestronglyMeasurable.smul h.measU).prodMk h.measV)

theorem ae_high (ν : Measure Y) (hmω : Measurable ω) :
    ∀ᵐ y ∂(ν.restrict {y | 1 ≤ ω y}), 1 ≤ ω y :=
  ae_restrict_mem (measurableSet_le measurable_const hmω)

end Damping.Energy
