module

public import Damping.DichotomyBounded
public import Weights.WaitSeries

@[expose] public section

/-! # Quantitative comparison of the damped and undamped tests -/

noncomputable section

open Set Filter MeasureTheory Kirchhoff.Weights

namespace Damping.Carleman

variable {γ φ : ℝ → ℝ} {G : ℝ}

/-- The inequality for the extended integrals also covers infinite
weights. The upper bound uses only the damping on the high ray. -/
theorem criterion_bounds (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hb : ∀ x ≥ 1, γ x ≤ G) (hφ : Weight φ) :
    (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) ≤ Waits.criterion γ φ ∧
      Waits.criterion γ φ ≤ ENNReal.ofReal (1+G) *
        ((∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) + ENNReal.ofReal G) := by
  constructor
  · have h := Dichotomy.criterion_mono (δ := fun _ => 0) (fun _ _ => le_rfl) hφ.2 hγ
      (fun _ _ => le_rfl)
    simpa only [Waits.criterion,add_zero,one_mul] using h
  · have hG := (hγ 1 le_rfl).trans (hb 1 le_rfl)
    have hG' := add_nonneg zero_le_one hG
    have he : (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (G / x^2)) = ENNReal.ofReal G := by
      obtain ⟨hi,hm⟩ := weight_const_mass G zero_lt_one
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
        fun x => div_nonneg hG (sq_nonneg x)),hm,div_one]
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (G / x^2)) :=
      (measurable_const.div (measurable_id.pow_const (2 : ℕ))).ennreal_ofReal
    rw [← he,← lintegral_add_right _ hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (Dichotomy.criterion_mono hγ hφ.2 hb (fun _ _ => le_rfl)).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [mul_div_assoc,add_div,ENNReal.ofReal_mul hG',
      ENNReal.ofReal_add (div_nonneg (hφ.2 _ hx) (sq_nonneg x)) (div_nonneg hG (sq_nonneg x))]

/-- Bounded nonnegative damping preserves divergence of the weight
integral, even without monotonicity of the damping. -/
theorem criterion_top_iff (hγ : ∀ x ≥ 1, 0 ≤ γ x) (hb : ∀ x ≥ 1, γ x ≤ G) (hφ : Weight φ) :
    Waits.criterion γ φ = ⊤ ↔ (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (φ x / x^2)) = ⊤ := by
  obtain ⟨hl,hu⟩ := criterion_bounds hγ hb hφ
  constructor
  · intro hi
    by_contra hj
    exact (not_lt_of_ge hi.ge) (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hj,ENNReal.ofReal_lt_top⟩)))
  · intro hj
    exact top_unique (hj.ge.trans hl)

end Damping.Carleman
