module

import Solution

/-!
# Tests for local existence and graph-space motion

The first application has a corner in the Kirchhoff law and a downward
jump in the damping. The time of existence is uniform before choosing
the measure space and the initial data. The second application tests
linear growth at high frequency.
-/

noncomputable section
open Set MeasureTheory Filter Damping.Local
open scoped RealInnerProductSpace NNReal

namespace Verification.Local

def law (s : ℝ) := 1 + ‖s - 1‖

private theorem law_lipschitz : LipschitzWith 1 law := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  unfold law
  rw [add_sub_add_left_eq_sub]
  have h := abs_norm_sub_norm_le (x - 1) (y - 1)
  rw [sub_sub_sub_cancel_right, Real.norm_eq_abs (x - y)] at h
  exact h

def jump (r : Ici (0 : ℝ)) : ℝ := if (r : ℝ) ≤ 1 then 1 else 0

private theorem jump_meas : Measurable jump :=
  Measurable.ite (p := fun r : Ici (0 : ℝ) => (r : ℝ) ≤ 1)
    (measurableSet_le measurable_subtypeVal measurable_const)
    measurable_const measurable_const

private theorem jump_nonneg (r : Ici (0 : ℝ)) : 0 ≤ jump r := by
  unfold jump
  split <;> norm_num

private theorem jump_bound (r : Ici (0 : ℝ)) : jump r ≤ 1 * (1 + (r : ℝ)) := by
  have hr : 0 ≤ (r : ℝ) := r.property
  unfold jump
  split <;> linarith

/-- At zero frequency the displacement remains part of the solution,
and its velocity is damped even though the frequency is zero. -/
theorem jump_example.{y,e} :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (Y : Type y) [MeasurableSpace Y] (ν : Measure Y) (E : Type e)
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (ω : Y → ℝ) (hω : ∀ y, 0 ≤ ω y), Measurable ω →
        ∀ (a : ℝ) (u₀ v₀ : Y → E), InDomain ν ω u₀ v₀ →
          (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ 7 →
          let g := fun y => jump ⟨ω y, hω y⟩
          let J := Icc a (a + δ)
          ∃ u v : ℝ → Y → E, IsSolution ν ω g law J a u₀ v₀ u v ∧
            IsGraphSolution ν ω g law J a u₀ v₀ u v ∧
            StronglyMeasurable (fun ty : J × Y => (u ty.1 ty.2, v ty.1 ty.2)) ∧
            ∀ᵐ y ∂ν, ∀ t ∈ J, ω y = 0 →
              IntervalIntegrable (fun s => v s y) volume a t ∧
              u t y = u₀ y + (∫ s in a..t, v s y) ∧
              v t y = Real.exp (-(2 * (t - a))) • v₀ y := by
  have hl : LocallyLipschitzOn (Ici 0) law := law_lipschitz.locallyLipschitz.locallyLipschitzOn
  have hpos (x : ℝ) (_ : 0 ≤ x) : 1 ≤ law x := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨δ, hδ, H⟩ := uniform_borel_interval.{y,e} hl zero_lt_one hpos
    (by norm_num : (1 : ℝ) ≤ 7)
  refine ⟨δ, hδ, ?_⟩
  intro Y _ ν E _ _ _ ω hω hmω a u₀ v₀ h₀ hB g J
  obtain ⟨u, v, hS, hG, hM, _⟩ := H Y ν E ω hω hmω jump 1
    jump_meas jump_nonneg jump_bound a u₀ v₀ h₀ hB
  refine ⟨u, v, hS, hG, hM, ?_⟩
  filter_upwards [Damping.Modal.displacement_ae hS ordConnected_Icc] with y hy t ht hy₀
  obtain ⟨hi, hu, hv⟩ := hy t ht ht.1
  refine ⟨hi, hu, ?_⟩
  have hγ : jump ⟨ω y, hω y⟩ = 1 := ite_eq_left (hy₀.trans_le zero_le_one)
  have he := hv hy₀
  rw [hγ, mul_one] at he
  exact he

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Y}
  {ω : Y → ℝ} {J : Set ℝ} {a : ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- For damping equal to the frequency, graph-space equations give a
single choice of modal representatives even on unbounded time intervals.
No common exceptional set is imposed on the input graph representatives. -/
theorem recover_linear (h : IsGraphSolution ν ω ω law J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (ha : J ⊆ Ici a)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    ∃ w z : ℝ → Y → E, IsSolution ν ω ω law J a u₀ v₀ w z ∧
      (∀ t ∈ J, u t =ᵐ[ν] w t ∧ v t =ᵐ[ν] z t) ∧
      StronglyMeasurable (fun ty : J × Y => (w ty.1 ty.2, z ty.1 ty.2)) ∧
      (∀ y, ContinuousOn (fun t => (w t y, z t y)) J) :=
  h.joint hJ ha hω hmω hω hmω law_lipschitz.continuous.continuousOn

/-- Linear damping is admissible at the endpoint for a derivative in
the dual graph norm, even for tests only in the quarter-power domain. -/
theorem test_linear (h : IsSolution ν ω ω law J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    {z : Y → E} (hz : MemLp z 2 ν) (hzq : MemLp (fun y => Real.sqrt (ω y) • z y) 2 ν) :
    let f := fun t y => (-(ω y * law (strain ν ω (u t)))) • (ω y • u t y) -
      (2 * ω y) • v t y
    ∀ t ∈ J, Integrable (fun y => ⟪v t y, z y⟫) ν ∧ Integrable (fun y => ⟪f t y, z y⟫) ν ∧
      HasDerivWithinAt (fun s => ∫ y, ⟪v s y, z y⟫ ∂ν) (∫ y, ⟪f t y, z y⟫ ∂ν) J t :=
  h.test_velocity hJ hω hmω hω hmω (G := 1)
    (fun _ => by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one)
    law_lipschitz.continuous.continuousOn hz hzq

/-- The displacement derivative and acceleration live in the two
graph norms on opposite sides of the pivot space. -/
theorem endpoint_derivatives (h : IsSolution ν ω ω law J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    ∃ U D : ℝ → Lp E 2 ν, ∃ V A : ℝ → StrongDual ℝ (Lp E 2 ν), ∀ t ∈ J,
      Quarter.Primal ω (u t) (U t) ∧ Quarter.Primal ω (v t) (D t) ∧
      HasDerivWithinAt U (D t) J t ∧ Quarter.Dual ω (v t) (V t) ∧
      Quarter.Dual ω (fun y => acc (ω y) (ω y) (law (strain ν ω (u t))) (u t y) (v t y)) (A t) ∧
      NormDerivative V (A t) J t := by
  obtain ⟨U, D, _, _, hu⟩ := h.quarter_derivative hJ hω hmω
  obtain ⟨V, A, _, _, hv⟩ := h.dual_derivative hJ hω hmω hω hmω (G := 1)
    (fun _ => by rw [one_mul]; exact le_add_of_nonneg_left zero_le_one)
    law_lipschitz.continuous.continuousOn
  exact ⟨U, D, V, A, fun t ht => ⟨(hu t ht).1, (hu t ht).2.1, (hu t ht).2.2, hv t ht⟩⟩

/-- The dual norm uses precisely the reciprocal graph density. -/
theorem dual_norm {f : Y → E} {A : StrongDual ℝ (Lp E 2 ν)}
    (h : Quarter.Dual ω f A) (hω : ∀ y, 0 ≤ ω y) :
    Integrable (fun y => ‖f y‖ ^ 2 / (1 + ω y)) ν ∧
      ‖A‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 / (1 + ω y) ∂ν :=
  h.norm_sq hω

end Verification.Local

#print axioms Damping.Local.uniform_interval
#print axioms Damping.Local.uniformLocal
#print axioms Damping.Local.uniform_borel_interval
#print axioms Damping.Local.Linear.continuous_path
#print axioms Damping.Local.Linear.measurable_paths
#print axioms Damping.Local.IsSolution.measurable_realization
#print axioms Damping.Local.IsSolution.displacement_derivative
#print axioms Damping.Local.IsSolution.quarter_derivative
#print axioms Damping.Local.IsSolution.dual_derivative
#print axioms Damping.Local.IsSolution.test_velocity
#print axioms Damping.Local.Quarter.primal_iff
#print axioms Damping.Local.Quarter.dual_iff
#print axioms Damping.Local.Quarter.Dual.norm_sq
#print axioms Damping.Local.motion_iff_dual
#print axioms Damping.Local.graph_iff_spectral
#print axioms Damping.Local.IsGraphSolution.unique
#print axioms Verification.Local.jump_example
#print axioms Verification.Local.recover_linear
#print axioms Verification.Local.test_linear
#print axioms Verification.Local.endpoint_derivatives
#print axioms Verification.Local.dual_norm
