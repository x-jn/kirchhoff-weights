module

public import Damping.EnergyPotential
public import Damping.EnergyStatic
public import Damping.EnergyTime

@[expose] public section

/-!
# From energy balance to uniform-in-time spectral estimates

The estimates are local on compact time segments, with constants depending
only on the initial energy, the modulus and the linear growth constant.
In particular no lower bound on the spectrum is used.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Energy

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ}
  {u v : ℝ → Y → E} {m : ℝ → ℝ} {J : Set ℝ} {a s t μ G : ℝ}

/-- Cancellation in the true energy derivative. The derivative of the
Kirchhoff coefficient itself does not occur. -/
theorem hasDerivWithinAt_total_of_rates (hm : ContinuousOn m (Ici 0))
    {R : ℝ} (hS : HasDerivWithinAt (fun r => Local.strain ν ω (u r)) R J t)
    (hV : HasDerivWithinAt (fun r => ∫ y, ‖v r y‖ ^ 2 ∂ν)
      (-m (Local.strain ν ω (u t)) * R - 4 * ∫ y, g y * ‖v t y‖ ^ 2 ∂ν) J t) :
    HasDerivWithinAt (fun r => total ν ω m (u r) (v r))
      (-4 * ∫ y, g y * ‖v t y‖ ^ 2 ∂ν) J t := by
  have hp := hasDerivWithinAt_potential hm (fun r => strain_nonneg ν ω (u r)) hS
  convert hV.add hp using 1 <;> first | rfl | ring

/-- The velocity loss between any two times equals the drop in total
energy divided by four. -/
theorem balance_of_rates
    (hJ : J.OrdConnected)
    (hE : ∀ r ∈ J, HasDerivWithinAt (fun r => total ν ω m (u r) (v r))
      (-4 * ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) J r)
    (hP : ContinuousOn (fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) J)
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
    total ν ω m (u t) (v t) +
      4 * (∫ r in s..t, ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) = total ν ω m (u s) (v s) :=
  loss_identity (F := fun r => total ν ω m (u r) (v r))
    (P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) hJ hs ht hst hE hP

/-- Coercivity bounds for the graph components of one state. -/
theorem strain_velocity_le {x z : Y → E} {B : ℝ}
    (hm : ContinuousOn m (Ici 0)) (hμ : 0 < μ) (hμm : ∀ S ≥ 0, μ ≤ m S)
    (hB : total ν ω m x z ≤ B) :
    Local.strain ν ω x ≤ B / μ ∧ (∫ y, ‖z y‖ ^ 2 ∂ν) ≤ B := by
  have h := (total_ge hm hμm ν ω x z).trans hB
  have hv : 0 ≤ ∫ y, ‖z y‖ ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  exact ⟨(le_div_iff₀' hμ).mpr ((le_add_of_nonneg_left hv).trans h),
    (le_add_of_nonneg_right (mul_nonneg hμ.le (strain_nonneg ν ω x))).trans h⟩

/-- A bound for the stiffness on the range allowed by the initial energy. -/
theorem stiffness_bound (hm : ContinuousOn m (Ici 0)) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ S ∈ Icc 0 B, m S ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.mono (show Icc 0 B ⊆ Ici (0 : ℝ) from Icc_subset_Ici_self))
  refine ⟨max 0 M, le_max_left _ _, fun S hS => ?_⟩
  have hMs := hM S hS
  rw [Real.norm_eq_abs] at hMs
  exact (le_abs_self _).trans (hMs.trans (le_max_right _ _))

/-- The high-frequency dissipation is nonnegative. -/
theorem dissipation_nonneg (hg : ∀ y, 0 ≤ g y) {c : ℝ} (hc : 0 ≤ c)
    (ν : Measure Y) (ω : Y → ℝ) (u v : Y → E) :
    0 ≤ dissipation ν ω g c u v :=
  integral_nonneg (fun y => mul_nonneg (hg y) (Modal.energy_nonneg hc _ _))

/-- Full high-frequency dissipation on a compact segment, with explicit
endpoint constants. The data entering the estimate are pointwise bounds
and the two derivative identities. -/
theorem dissipation_bound_of_rates
    (hJ : J.OrdConnected)
    (hdom : ∀ r ∈ J, Local.InDomain ν ω (u r) (v r))
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hG : 0 ≤ G)
    (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : ContinuousOn m (Ici 0)) (hμ : 0 < μ) (hμm : ∀ S ≥ 0, μ ≤ m S)
    (hE : ∀ r ∈ J, HasDerivWithinAt (fun r => total ν ω m (u r) (v r))
      (-4 * ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) J r)
    (hP : ContinuousOn (fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) J)
    (hQ : ContinuousOn (fun r => ∫ y in {y | 1 ≤ ω y},
      Modal.crossSlope (g y) (g y / ω y) (m (Local.strain ν ω (u r)))
        (ω y • u r y) (v r y) ∂ν) J)
    (hX : ∀ r ∈ J, HasDerivWithinAt (fun r => cross ν ω g (u r) (v r))
      (∫ y in {y | 1 ≤ ω y},
        Modal.crossSlope (g y) (g y / ω y) (m (Local.strain ν ω (u r)))
          (ω y • u r y) (v r y) ∂ν) J r)
    (hD : ContinuousOn (fun r => dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)) J)
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) {B : ℝ}
    (hB : total ν ω m (u s) (v s) ≤ B) :
    IntervalIntegrable (fun r => dissipation ν ω g (m (Local.strain ν ω (u r)))
      (u r) (v r)) volume s t ∧
    (∫ r in s..t, dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r)) ≤
      (3 + 4 * (2 * G) ^ 2 / μ) * (B / 4) + 4 * (2 * G * (B + B / μ)) := by
  have hP₀ : ∀ r ∈ J, 0 ≤ ∫ y, g y * ‖v r y‖ ^ 2 ∂ν :=
    fun r _ => integral_nonneg (fun y => mul_nonneg (hg y) (sq_nonneg _))
  have hb := loss_bound (F := fun r => total ν ω m (u r) (v r))
    (P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) hJ hs ht hst hE hP
    (total_nonneg hm hμ.le hμm ν ω (u t) (v t)) hP₀
  have hbound (r : ℝ) (hr : r ∈ J) (hBr : total ν ω m (u r) (v r) ≤ B) :
      |cross ν ω g (u r) (v r)| ≤ 2 * G * (B + B / μ) := by
    obtain ⟨hS, hV⟩ := strain_velocity_le hm hμ hμm hBr
    exact (abs_cross_le (hdom r hr) hω hmω hg hmg hG hgG).trans
      (mul_le_mul_of_nonneg_left (add_le_add hV hS) (by positivity))
  refine integrate_full_dissipation (F := fun r => cross ν ω g (u r) (v r))
    (P := fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν)
    (D := fun r => dissipation ν ω g (m (Local.strain ν ω (u r))) (u r) (v r))
    (Q := fun r => ∫ y in {y | 1 ≤ ω y}, Modal.crossSlope (g y) (g y / ω y)
      (m (Local.strain ν ω (u r))) (ω y • u r y) (v r y) ∂ν)
    (C := 3 + 4 * (2 * G) ^ 2 / μ) hJ hs ht hst hX hQ hP hD (by positivity) ?_
    (hb.2.trans (div_le_div_of_nonneg_right hB (by norm_num)))
    (hbound s hs hB) (hbound t ht (hb.1.trans hB))
  intro r hr
  exact dissipation_le (hdom r hr) hω hmω hg hmg hG hgG hμ (hμm _ (strain_nonneg ν ω (u r)))

end Damping.Energy
