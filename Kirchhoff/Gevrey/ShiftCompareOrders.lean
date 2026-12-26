module

public import Kirchhoff.Gevrey.ShiftCompare
public import Kirchhoff.Gevrey.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The threshold in the logarithmic order

The spectrum, coefficients and radius convention are the same as for
Gevrey data. A finite positive radius at one logarithmic order determines
the behavior at every other order, including the analytic order zero.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter

section
attribute [local instance] Kirchhoff.numeralTwo

/-- The logarithmic spectral condition at a real order and a real radius. -/
def PhiData (p r : ℝ) (v₀ v₁ : ℝ → ℝ) : Prop :=
  Summable (fun n => exp (2*r*phi p (freq n)) *
    (freq n ^ 2 * coeff v₀ n ^ 2 + coeff v₁ n ^ 2))

end

variable {p q r d R : ℝ} {f g : ℝ → ℝ}

theorem phiData_zero_iff : PhiData 0 r f g ↔ GevreyData 1 r f g := by
  simp only [PhiData, GevreyData, phi, Real.rpow_zero, div_one, Real.rpow_one]

/-- Increasing the logarithmic order absorbs any fixed change of radius. -/
theorem eventually_phi_le (hpq : p < q) (hr : 0 < r) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, d * phi q (freq n) ≤ r * phi p (freq n) := by
  have ht : Tendsto (fun n : ℕ => exp 1 + freq n) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hz := (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp (Real.tendsto_log_atTop.comp ht)
  filter_upwards [hz.eventually (eventually_ge_atTop (d/r))] with n hn
  have hfreq : 0 < freq n := by unfold freq; positivity
  have hl := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans
    (lt_add_of_pos_right (exp 1) hfreq))
  change d / r ≤ log (exp 1 + freq n) ^ (q - p) at hn
  rw [Real.rpow_sub hl] at hn
  have hh := (div_le_div_iff₀ hr (Real.rpow_pos_of_pos hl p)).mp hn
  rw [phi, phi, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hl q) (Real.rpow_pos_of_pos hl p)]
  linarith only [mul_le_mul_of_nonneg_right hh hfreq.le]

theorem PhiData.of_lt (h : PhiData p r f g) (hr : 0 < r) (hpq : p < q) (_hd : 0 < d) :
    PhiData q d f g := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_phi_le hpq hr d)
  unfold PhiData at h ⊢
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ ((summable_nat_add_iff N).mpr h)
  intro n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hN (n+N) (Nat.le_add_left ..)) (by norm_num)

/-- A lower and an upper radius bound at p distinguish all logarithmic orders.
Both bounds apply to the same pair of functions. -/
theorem order_threshold (h : PhiData p r f g) (hr : 0 < r) (hR : 0 < R)
    (hb : ¬ PhiData p R f g) :
    (∀ q : ℝ, q < p → ∀ s : ℝ, 0 < s → ¬ PhiData q s f g) ∧
    (∀ q : ℝ, p < q → ∀ s : ℝ, 0 < s → PhiData q s f g) :=
  ⟨fun _ hq _ hs hd => hb (hd.of_lt hs hq hR), fun _ hq _ hs => h.of_lt hr hq hs⟩

/-- The exact interval of orders admitting a positive radius, and of orders
admitting every positive radius, for one fixed datum. -/
theorem order_iff (h : PhiData p r f g) (hr : 0 < r) (hR : 0 < R)
    (hb : ¬ PhiData p R f g) (q : ℝ) :
    ((∃ s : ℝ, 0 < s ∧ PhiData q s f g) ↔ p ≤ q) ∧
    ((∀ s : ℝ, 0 < s → PhiData q s f g) ↔ p < q) := by
  obtain ⟨hlo,hhi⟩ := order_threshold h hr hR hb
  constructor
  · constructor
    · rintro ⟨s,hs,hw⟩
      exact le_of_not_gt fun hq => hlo q hq s hs hw
    · rintro hq
      rcases hq.eq_or_lt with rfl | hq
      · exact ⟨r,hr,h⟩
      · exact ⟨r,hr,hhi q hq r hr⟩
  · refine ⟨?_, hhi q⟩
    intro hw
    rcases lt_trichotomy p q with hq | rfl | hq
    · exact hq
    · exact (hb (hw R hR)).elim
    · exact (hlo q hq R hR (hw R hR)).elim

/-- A finite logarithmic radius at any positive order excludes analytic data. -/
theorem not_analytic (hp : 0 < p) (hR : 0 < R) (hb : ¬ PhiData p R f g)
    (r : ℝ) (hr : 0 < r) : ¬ GevreyData 1 r f g :=
  fun hd => hb ((phiData_zero_iff.mpr hd).of_lt hr hp hR)

#print axioms order_iff
#print axioms not_analytic
#print axioms phiData_zero_iff
#print axioms PhiData.of_lt
#print axioms order_threshold

end Kirchhoff.Gevrey.Scale
