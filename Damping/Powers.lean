module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Power damping and the integral threshold

The nonnegative integral in (1.3) is tested using `IntegrableOn` on the
open ray above one. Lebesgue measure assigns zero mass to the endpoint.
No value of an improper real integral is used to signal divergence.
-/

noncomputable section

namespace Damping.Powers

open Set MeasureTheory Real

/-- The damping law for frequencies `x ≥ 0`, with `x^0 = 1` even at zero. -/
def power (δ σ x : ℝ) : ℝ := δ * x ^ (2 * σ)

/-- The critical Gevrey order, used for `0 ≤ σ < 1/4`. -/
def critical (σ : ℝ) : ℝ := 1 / (1 - 2 * σ)

variable {δ σ θ x : ℝ} {γ φ : ℝ → ℝ}

private theorem tail_measurable (hm : MonotoneOn φ (Ici 1)) :
    AEMeasurable φ (volume.restrict (Ioi 1)) := by
  have h : Monotone (fun x => φ (max 1 x)) :=
    fun x y hxy => hm (mem_Ici.mpr (le_max_left 1 x)) (mem_Ici.mpr (le_max_left 1 y))
      (max_le_max le_rfl hxy)
  exact h.measurable.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx => congrArg φ (max_eq_right (mem_Ioi.mp hx).le))

private theorem dominated {f g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 1))
    (hm : AEMeasurable f (volume.restrict (Ioi 1)))
    (h : ∀ x > 1, 0 ≤ f x ∧ f x ≤ g x) :
    IntegrableOn f (Ioi 1) :=
  Integrable.mono_nonneg hg hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (h x hx).1)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (h x hx).2)

private theorem inv_square_integrable :
    IntegrableOn (fun x : ℝ => 1 / x^2) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
    zero_lt_one).congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Real.rpow_neg (zero_lt_one.trans (mem_Ioi.mp hx)).le, Real.rpow_two, one_div]

/-- For zero weight, the lower-order term `γ/x²` does not affect convergence.
This reduction also works for monotone dampings which vanish on a long interval. -/
theorem zeroWeight_iff (hm : MonotoneOn γ (Ici 1)) (hp : ∀ x ≥ 1, 0 ≤ γ x) :
    IntegrableOn (fun x => (1+γ x)*(0+γ x)/x^2) (Ioi 1) ↔
      IntegrableOn (fun x => γ x ^ 2 / x^2) (Ioi 1) := by
  have mg := tail_measurable hm
  have ms := (measurable_id' (α := ℝ)).aemeasurable
    (μ := volume.restrict (Ioi 1)) |>.pow_const (2 : ℕ)
  constructor
  · intro h
    refine dominated h ((mg.pow_const (2 : ℕ)).div ms) ?_
    intro x hx
    have hγ := hp x hx.le
    exact ⟨by positivity, div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg x)⟩
  · intro h
    have ht : IntegrableOn (fun x => 1 / x^2 + 2 * (γ x ^ 2 / x^2)) (Ioi 1) :=
      inv_square_integrable.add (Integrable.const_mul h 2)
    refine dominated ht (((aemeasurable_const.add mg).mul (aemeasurable_const.add mg)).div ms) ?_
    intro x hx
    have hγ := hp x hx.le
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (γ x - 1)]) (sq_nonneg x)

/-- Separate the weight term and the cost already present at weight zero. -/
theorem split_iff (hgm : MonotoneOn γ (Ici 1)) (hgp : ∀ x ≥ 1, 0 ≤ γ x)
    (hm : MonotoneOn φ (Ici 1)) (hp : ∀ x ≥ 1, 0 ≤ φ x) :
    IntegrableOn (fun x => (1+γ x)*(φ x+γ x)/x^2) (Ioi 1) ↔
      IntegrableOn (fun x => (1+γ x)*φ x/x^2) (Ioi 1) ∧
      IntegrableOn (fun x => γ x ^ 2 / x^2) (Ioi 1) := by
  rw [← zeroWeight_iff hgm hgp]
  have mg := tail_measurable hgm
  have mp := tail_measurable hm
  have ms := (measurable_id' (α := ℝ)).aemeasurable
    (μ := volume.restrict (Ioi 1)) |>.pow_const (2 : ℕ)
  constructor
  · intro h
    constructor
    · refine dominated h (((aemeasurable_const.add mg).mul mp).div ms) ?_
      intro x hx
      have hγ := hgp x hx.le
      have hφ := hp x hx.le
      exact ⟨by positivity, div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hγ) (by positivity)) (sq_nonneg x)⟩
    · refine dominated h (((aemeasurable_const.add mg).mul (aemeasurable_const.add mg)).div ms) ?_
      intro x hx
      have hγ := hgp x hx.le
      have hφ := hp x hx.le
      exact ⟨by positivity, div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left hφ _) (by positivity)) (sq_nonneg x)⟩
  · rintro ⟨h₁,h₂⟩
    refine (h₁.add h₂).congr_fun ?_ measurableSet_Ioi
    intro x _
    simp only [Pi.add_apply, zero_add, mul_add, add_div]

/-- Regression at zero damping. -/
theorem undamped_iff (φ : ℝ → ℝ) :
    IntegrableOn (fun x => (1+(0 : ℝ))*(φ x+0)/x^2) (Ioi 1) ↔
      IntegrableOn (fun x => φ x/x^2) (Ioi 1) := by
  simp

theorem power_nonneg (hδ : 0 ≤ δ) (σ : ℝ) (hx : 0 ≤ x) :
    0 ≤ power δ σ x :=
  mul_nonneg hδ (Real.rpow_nonneg hx _)

theorem power_mono (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) :
    MonotoneOn (power δ σ) (Ici 0) :=
  fun _ hx _ _ hxy => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx hxy (by positivity)) hδ

theorem power_continuous (δ : ℝ) (hσ : 0 ≤ σ) :
    Continuous (power δ σ) :=
  continuous_const.mul (Real.continuous_rpow_const (by positivity))

theorem power_measurable (δ : ℝ) (hσ : 0 ≤ σ) :
    Measurable (power δ σ) :=
  (power_continuous δ hσ).measurable

theorem power_growth (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ ≤ 1/2)
    (hx : 0 ≤ x) : power δ σ x ≤ δ * (1+x) := by
  apply mul_le_mul_of_nonneg_left _ hδ
  calc
    _ ≤ (1+x) ^ (2*σ) := Real.rpow_le_rpow hx (by linarith) (by positivity)
    _ ≤ (1+x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1+x := Real.rpow_one _

private theorem power_square_eq (δ σ : ℝ) (hx : 0 < x) :
    power δ σ x ^ 2 / x ^ 2 = δ ^ 2 * x ^ (4*σ-2) := by
  rw [Real.rpow_sub hx, Real.rpow_two, show 4*σ = 2*σ + 2*σ by ring,
    Real.rpow_add hx, power]
  ring

/-- Finiteness of the smooth-data integral is equivalent to being strictly
below one quarter. This statement about the integral includes `σ = 1/2`. -/
theorem power_smooth_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    IntegrableOn (fun x => (1+power δ σ x)*(0+power δ σ x)/x^2) (Ioi 1) ↔
      σ < 1/4 := by
  rw [zeroWeight_iff ((power_mono hδ.le hσ).mono (Ici_subset_Ici.mpr zero_le_one))
    (fun x hx => power_nonneg hδ.le _ (zero_le_one.trans hx))]
  calc
    _ ↔ IntegrableOn (fun x : ℝ => δ^2 * x ^ (4*σ-2)) (Ioi 1) volume :=
      integrableOn_congr_fun (fun x hx => power_square_eq δ σ (zero_lt_one.trans hx))
        measurableSet_Ioi
    _ ↔ IntegrableOn (fun x : ℝ => x ^ (4*σ-2)) (Ioi 1) volume := by
      unfold IntegrableOn
      exact integrable_const_mul_iff (c := δ^2) (μ := volume.restrict (Ioi (1 : ℝ)))
        (isUnit_iff_ne_zero.mpr (by positivity)) (fun x : ℝ => x ^ (4*σ-2))
    _ ↔ 4*σ-2 < -1 := integrableOn_Ioi_rpow_iff zero_lt_one
    _ ↔ σ < 1/4 := by constructor <;> intro h <;> linarith

/-- Comparison with the weighted power test in Corollary 1.3. -/
theorem subcritical_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (hm : MonotoneOn φ (Ici 1)) (hp : ∀ x ≥ 1, 0 ≤ φ x) :
    IntegrableOn (fun x => (1+power δ σ x)*(φ x+power δ σ x)/x^2) (Ioi 1) ↔
      IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) := by
  have hgm := (power_mono hδ.le hσ).mono (Ici_subset_Ici.mpr zero_le_one)
  have hgp : ∀ x ≥ 1, 0 ≤ power δ σ x :=
    fun x hx => power_nonneg hδ.le σ (zero_le_one.trans hx)
  have hi := (zeroWeight_iff hgm hgp).mp ((power_smooth_iff hδ hσ).mpr hlt)
  rw [split_iff hgm hgp hm hp, and_iff_left hi]
  have mp := tail_measurable hm
  have mx := (measurable_id' (α := ℝ)).aemeasurable (μ := volume.restrict (Ioi 1))
  constructor
  · intro h
    refine (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hδ.ne')
      (fun x => φ x * x^(2*σ-2))).mp ?_
    refine dominated h ((mp.mul (mx.pow_const (2*σ-2))).const_mul δ) ?_
    intro x hx
    have hφ := hp x hx.le
    have hx0 : 0 < x := zero_lt_one.trans hx
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_sub hx0, Real.rpow_two, ← mul_div_assoc, ← mul_div_assoc, power]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg x)
  · intro h
    have ht : IntegrableOn (fun x => (1+δ) * (φ x * x^(2*σ-2))) (Ioi 1) :=
      Integrable.const_mul h _
    have mg := tail_measurable hgm
    refine dominated ht (((aemeasurable_const.add mg).mul mp).div (mx.pow_const (2 : ℕ))) ?_
    intro x hx
    have hφ := hp x hx.le
    have hγ := hgp x hx.le
    have hx0 : 0 < x := zero_lt_one.trans hx
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_sub hx0, Real.rpow_two, ← mul_div_assoc, ← mul_div_assoc, power]
    have hh := mul_le_mul_of_nonneg_right
      (Real.one_le_rpow hx.le (show 0 ≤ 2*σ by positivity)) hφ
    exact div_le_div_of_nonneg_right (by nlinarith only [hh]) (sq_nonneg x)

end Damping.Powers
