module

public import Damping.PowersAbsorb
public import Damping.PowersCriteria
public import Damping.LocalDefs

@[expose] public section

/-!
# Gevrey data on an arbitrary spectral measure space

The two initial components may have different radii. Their minimum is
sufficient for both the graph norm and the weighted energy. No spectral
gap or countability hypothesis enters the argument.
-/

noncomputable section

namespace Damping.Powers

open Real MeasureTheory Set

variable {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : Measure Y} {ω : Y → ℝ} {u v : Y → E}
    {a r r₀ r₁ s x : ℝ}

private theorem polynomial_bounds (hx : 0 ≤ x) :
    (1+x)*x^2 ≤ 2*(1+x^3) ∧ 1+x ≤ 2*(1+x^3) := by
  rcases le_total x 1 with h | h
  · have h₂ : x^2 ≤ 1 := pow_le_one₀ hx h
    constructor <;> nlinarith [pow_nonneg hx 3]
  · have h₂ : x ≤ x^2 := by nlinarith
    have h₃ : x^2 ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ hx]
    constructor <;> linarith

private theorem absorb_polynomial (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ R : ℝ, r ≤ R →
      exp (r * x ^ a) * (2 * (1 + x^3)) ≤ C * exp (2 * R * x ^ a) := by
  obtain ⟨c, hc, hh⟩ := absorb_rpow (by norm_num : (0 : ℝ) ≤ 3) ha hr
  refine ⟨2*(1+c), by positivity, fun x hx R hR => ?_⟩
  have h₁ := Real.one_le_exp (mul_nonneg hr.le (Real.rpow_nonneg hx a))
  have h₂ := hh x hx
  rw [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast] at h₂
  calc
    _ ≤ exp (r * x ^ a) * (2 * (exp (r * x ^ a) + c * exp (r * x ^ a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (by norm_num)) (exp_pos _).le
    _ = 2*(1+c) * exp (r*x^a + r*x^a) := by rw [Real.exp_add]; ring
    _ ≤ 2*(1+c) * exp (2*R*x^a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hx a)]

private theorem density_bound (ha : 0 < a) (hr : 0 < r)
    (h₀ : r ≤ r₀) (h₁ : r ≤ r₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ U V : E,
      exp (r * x^a) * Local.density x U V ≤
        C * (exp (2*r₀*x^a) * ‖U‖^2 + exp (2*r₁*x^a) * ‖V‖^2) := by
  obtain ⟨C,hC,h⟩ := absorb_polynomial ha hr
  refine ⟨C,hC,fun x hx U V => ?_⟩
  have hb := polynomial_bounds hx
  have hU := (mul_le_mul_of_nonneg_left hb.1 (exp_pos _).le).trans (h x hx _ h₀)
  have hV := (mul_le_mul_of_nonneg_left hb.2 (exp_pos _).le).trans (h x hx _ h₁)
  rw [Local.density, norm_smul, Real.norm_of_nonneg hx]
  linarith only [mul_le_mul_of_nonneg_right hU (sq_nonneg ‖U‖),
    mul_le_mul_of_nonneg_right hV (sq_nonneg ‖V‖)]

/-- Separate Gevrey radii give a single positive radius for the energy
condition of Theorem 1.1(a) and membership in the graph domain. -/
theorem gevrey_data (hs : 0 < s)
    (hω : AEMeasurable ω ν) (hn : ∀ᵐ y ∂ν, 0 ≤ ω y)
    (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (h₀ : ∃ r > (0 : ℝ), Integrable (fun y => exp (2*r*(ω y)^(1/s))*‖u y‖^2) ν)
    (h₁ : ∃ r > (0 : ℝ), Integrable (fun y => exp (2*r*(ω y)^(1/s))*‖v y‖^2) ν) :
    Local.InDomain ν ω u v ∧ ∃ r > (0 : ℝ),
      IntegrableOn (fun y => ω y * exp (r * (ω y)^(1/s)) *
        (‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2)) {y | 1 ≤ ω y} ν := by
  obtain ⟨r₀,hr₀,h₀⟩ := h₀
  obtain ⟨r₁,hr₁,h₁⟩ := h₁
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hw := hω.aestronglyMeasurable
  have hpair : AEStronglyMeasurable (fun y => ‖ω y • u y‖ ^ 2 + ‖v y‖ ^ 2) ν :=
    ((hw.smul hu).norm.pow 2).add (hv.norm.pow 2)
  have hd : AEStronglyMeasurable (fun y => Local.density (ω y) (u y) (v y)) ν :=
    (aestronglyMeasurable_const.add hw).mul hpair
  have he : AEStronglyMeasurable (fun y => exp (r * (ω y)^(1/s))) ν :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((hω.pow_const (1/s)).const_mul r)).aestronglyMeasurable
  obtain ⟨C,_,hC⟩ := density_bound (E := E) (one_div_pos.mpr hs) hr
    (min_le_left r₀ r₁) (min_le_right r₀ r₁)
  have hwt : Integrable (fun y => exp (r * (ω y)^(1/s)) *
      Local.density (ω y) (u y) (v y)) ν := by
    refine ((h₀.add h₁).const_mul C).mono_nonneg (he.mul hd) ?_ ?_
    · filter_upwards [hn] with y hy
      unfold Local.density
      positivity
    · filter_upwards [hn] with y hy
      exact hC _ hy _ _
  refine ⟨⟨hu,hv,?_,?_⟩,r,hr,?_⟩
  · refine h₀.mono_nonneg (hu.norm.pow 2) (Filter.Eventually.of_forall fun y => sq_nonneg _) ?_
    filter_upwards [hn] with y hy
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by positivity))
  · refine hwt.mono_nonneg hd ?_ ?_
    · filter_upwards [hn] with y hy
      unfold Local.density
      positivity
    · filter_upwards [hn] with y hy
      exact le_mul_of_one_le_left (by unfold Local.density; positivity)
        (Real.one_le_exp (by positivity))
  · apply Integrable.integrableOn
    refine hwt.mono_nonneg ((hw.mul he).mul hpair) ?_ ?_
    · filter_upwards [hn] with y hy
      positivity
    · filter_upwards [hn] with y hy
      rw [Local.density, ← mul_assoc, mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)
        (by positivity)

end Damping.Powers
