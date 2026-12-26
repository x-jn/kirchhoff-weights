module

public import Damping.PowersCriteria

@[expose] public section

/-!
# Further comparisons for the threshold integral

Bounded damping has the undamped weight criterion. The power criterion
also separates into a smooth-data test and a weighted test for every
nonnegative damping exponent.
-/

noncomputable section

namespace Damping.Powers

open Set MeasureTheory Real

variable {γ φ : ℝ → ℝ}

private theorem measurable_tail (h : MonotoneOn φ (Ici 1)) :
    AEMeasurable φ (volume.restrict (Ioi 1)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
  have hm : Monotone (fun x : Ioi (1 : ℝ) => φ x) :=
    fun x y hxy => h (mem_Ioi.mp x.property).le (mem_Ioi.mp y.property).le hxy
  exact hm.measurable

/-- Bounded nonnegative damping leaves the quasi-analytic weight criterion
unchanged, including the case of constant friction. -/
theorem bounded_iff {B : ℝ} (hgm : MonotoneOn γ (Ici 1)) (hgp : ∀ x ≥ 1, 0 ≤ γ x)
    (hb : ∀ x ≥ 1, γ x ≤ B) (hm : MonotoneOn φ (Ici 1)) (hp : ∀ x ≥ 1, 0 ≤ φ x) :
    IntegrableOn (fun x => (1+γ x)*(φ x+γ x)/x^2) (Ioi 1) ↔
      IntegrableOn (fun x => φ x / x^2) (Ioi 1) := by
  have hB : 0 ≤ B := (hgp 1 le_rfl).trans (hb 1 le_rfl)
  have mg := measurable_tail hgm
  have mp := measurable_tail hm
  have mx := (measurable_id' (α := ℝ)).aemeasurable
    (μ := volume.restrict (Ioi 1)) |>.pow_const (2 : ℕ)
  have hsq : IntegrableOn (fun x => γ x ^ 2 / x ^ 2) (Ioi 1) := by
    have h := (power_smooth_iff (show 0 < 1+B by positivity)
      (show (0 : ℝ) ≤ 0 by rfl)).mpr (by norm_num)
    simp only [power_zero, zero_add] at h
    refine Integrable.mono' h ((mg.pow_const (2 : ℕ)).div mx).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hg := hgp x (mem_Ioi.mp hx).le
    have hc := hb x (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg x)
  rw [split_iff hgm hgp hm hp, and_iff_left hsq]
  constructor
  · intro h
    refine Integrable.mono' h (mp.div mx).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hg := hgp x (mem_Ioi.mp hx).le
    have hf := hp x (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg x)
  · intro h
    refine (Integrable.const_mul h (1+B)).mono'
      (((aemeasurable_const.add mg).mul mp).div mx).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hg := hgp x (mem_Ioi.mp hx).le
    have hf := hp x (mem_Ioi.mp hx).le
    have hc := hb x (mem_Ioi.mp hx).le
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg x)

/-- This equivalence is a statement about the nonnegative integral.
It does not require the strict sublinear growth hypothesis for `γ`. -/
theorem general_iff {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ)
    (hm : MonotoneOn φ (Ici 1)) (hp : ∀ x ≥ 1, 0 ≤ φ x) :
    IntegrableOn (fun x => (1+power δ σ x)*(φ x+power δ σ x)/x^2) (Ioi 1) ↔
      σ < 1/4 ∧ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) := by
  have hgm := (power_mono hδ.le hσ).mono (Ici_subset_Ici.mpr zero_le_one)
  have hgp : ∀ x ≥ 1, 0 ≤ power δ σ x :=
    fun _ hx => power_nonneg hδ.le σ (zero_le_one.trans hx)
  constructor
  · intro hi
    have hs := (split_iff hgm hgp hm hp).mp hi
    have hlt := (power_smooth_iff hδ hσ).mp ((zeroWeight_iff hgm hgp).mpr hs.2)
    exact ⟨hlt, (subcritical_iff hδ hσ hlt hm hp).mp hi⟩
  · rintro ⟨hlt, hi⟩
    exact (subcritical_iff hδ hσ hlt hm hp).mpr hi

end Damping.Powers
