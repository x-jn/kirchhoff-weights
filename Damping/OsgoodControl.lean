module

public import Damping.OsgoodBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The control integrals on finite lifetimes and for the decay estimate

The hypotheses on dissipation concern only compact time intervals. They
suffice for uniform bounds up to a finite or infinite right endpoint.
-/

open Set MeasureTheory

namespace Damping.Osgood

variable {D W n y dy : ℝ → ℝ} {J : Set ℝ} {a b c B C d M : ℝ}

/-- The tail left over by the high frequency estimate has mass at most
the reciprocal decay rate on every compact forward interval. -/
theorem exp_control (hd : 0 < d) (hab : a ≤ b) :
    IntervalIntegrable (fun u => Real.exp (-d * (u-a))) volume a b ∧
      (∫ u in a..b, Real.exp (-d * (u-a))) ≤ 1/d := by
  let f (u : ℝ) := Real.exp (-d * (u-a))
  have hc : Continuous f :=
    (continuous_const.mul (continuous_id.sub continuous_const)).rexp
  have hi : IntervalIntegrable f volume a b := hc.intervalIntegrable a b
  refine ⟨hi, ?_⟩
  have he : (∫ u in a..b, f u) = -f b / d - (-f a / d) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u => -f u / d)
      hab (hc.neg.div_const d).continuousOn _ hi
    intro u _
    have hf := (((((hasDerivAt_id' u).sub_const a).const_mul (-d)).exp).neg).div_const d
    simpa [f, mul_neg, mul_div_cancel_right₀ _ hd.ne'] using hf
  change (∫ u in a..b, f u) ≤ _
  rw [he, ← sub_div]
  apply div_le_div_of_nonneg_right _ hd.le
  have ha : f a = 1 := by simp [f]
  have hb : 0 < f b := Real.exp_pos _
  linarith only [ha, hb]

/-- Integrability on the full half-line, whenever that of the dissipation
is given directly. -/
theorem integrableOn_decay (hd : 0 < d) (hD : IntegrableOn D (Ioi a)) (C : ℝ) :
    IntegrableOn (fun u => C * (D u + Real.exp (-d * (u-a)))) (Ioi a) := by
  have he : IntegrableOn (fun u => Real.exp (-d * (u-a))) (Ioi a) := by
    simp_rw [mul_sub, Real.exp_sub]
    exact Integrable.div_const (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) a) _
  exact Integrable.const_mul (Integrable.add hD he) C

theorem integrable_decay (hC : 0 ≤ C) (hd : 0 < d)
    (hD : ∀ t ∈ J, a ≤ t → IntervalIntegrable D volume a t ∧ (∫ u in a..t, D u) ≤ B) :
    ∀ t ∈ J, a ≤ t →
      IntervalIntegrable (fun u => C * (D u + Real.exp (-d * (u-a)))) volume a t ∧
      (∫ u in a..t, C * (D u + Real.exp (-d * (u-a)))) ≤ C * (B + 1/d) := by
  intro t ht hat
  obtain ⟨hi, hb⟩ := hD t ht hat
  obtain ⟨he, hle⟩ := exp_control hd hat
  refine ⟨(hi.add he).const_mul C, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi he]
  exact mul_le_mul_of_nonneg_left (add_le_add hb hle) hC

theorem integrable_finite (hC : 0 ≤ C) (hb : ∀ t ∈ J, t ≤ M)
    (hD : ∀ t ∈ J, a ≤ t → IntervalIntegrable D volume a t ∧ (∫ u in a..t, D u) ≤ B) :
    ∀ t ∈ J, a ≤ t →
      IntervalIntegrable (fun u => C * (D u + 1)) volume a t ∧
      (∫ u in a..t, C * (D u + 1)) ≤ C * (B + (M-a)) := by
  intro t ht hat
  obtain ⟨hi, hle⟩ := hD t ht hat
  have h1 : IntervalIntegrable (fun _ => (1 : ℝ)) volume a t := intervalIntegrable_const
  refine ⟨(hi.add h1).const_mul C, ?_⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi h1,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hle (sub_le_sub (hb _ ht) le_rfl)) hC

/-- A finite lifetime allows a constant term in the control. -/
theorem bounded_finite
    (hdiv : Diverges W n) (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hya : 0 ≤ y a) (hy : MonotoneOn y J)
    (hcont : ContinuousOn y J)
    (hdy : ∀ t ∈ J, a < t → HasDerivAt y (dy t) t)
    (hint : ∀ t ∈ J, a ≤ t → IntervalIntegrable dy volume a t)
    (hC : 0 ≤ C) (hb : ∃ M > (0 : ℝ), ∀ t ∈ J, t ≤ M)
    (hD : ∀ t ∈ J, a ≤ t → IntervalIntegrable D volume a t ∧ (∫ u in a..t, D u) ≤ B)
    (hdiff : ∀ x ≥ 1, ∀ t ∈ J, a ≤ t → y t ≤ c * (W x - W 1) →
      dy t ≤ n x * (C * (D t + 1))) :
    ∃ K : ℝ, ∀ t ∈ J, a ≤ t → y t ≤ K := by
  obtain ⟨M, _, hM⟩ := hb
  exact bounded_of_deriv_on hdiv hW hn hn₁ hc hJ ha hya hy hcont hdy hint
    (integrable_finite hC hM hD) hdiff

/-- Under a positive damping floor and a spectral gap the control term
decays exponentially, so no upper endpoint of the time interval is needed. -/
theorem bounded_decay
    (hdiv : Diverges W n) (hW : MonotoneOn W (Ici 1)) (hn : MonotoneOn n (Ici 1))
    (hn₁ : 0 < n 1) (hc : 0 < c)
    (hJ : J.OrdConnected) (ha : a ∈ J) (hya : 0 ≤ y a) (hy : MonotoneOn y J)
    (hcont : ContinuousOn y J)
    (hdy : ∀ t ∈ J, a < t → HasDerivAt y (dy t) t)
    (hint : ∀ t ∈ J, a ≤ t → IntervalIntegrable dy volume a t)
    (hC : 0 ≤ C) (hd : 0 < d)
    (hD : ∀ t ∈ J, a ≤ t → IntervalIntegrable D volume a t ∧ (∫ u in a..t, D u) ≤ B)
    (hdiff : ∀ x ≥ 1, ∀ t ∈ J, a ≤ t → y t ≤ c * (W x - W 1) →
      dy t ≤ n x * (C * (D t + Real.exp (-d * (t-a))))) :
    ∃ K : ℝ, ∀ t ∈ J, a ≤ t → y t ≤ K :=
  bounded_of_deriv_on hdiv hW hn hn₁ hc hJ ha hya hy hcont hdy hint
    (integrable_decay hC hd hD) hdiff

end Damping.Osgood
