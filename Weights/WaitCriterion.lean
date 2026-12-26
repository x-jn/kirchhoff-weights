module

public import Weights.WaitSchedule
public import Weights.WaitData
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The integral criterion for geometric sampling and waiting schedules

This is a criterion for the numerical time budget independently of the
dynamical construction. The lower comparison works in the presence of
arbitrary discontinuities and the upper comparison uses the next sample.
-/

noncomputable section
namespace Kirchhoff.Weights

open Filter MeasureTheory Set
open scoped Topology

variable {φ : ℝ → ℝ} {a R : ℝ}

private theorem weight_compact (hw : IsWeight φ) {x y : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun t => φ t / t^2) (Icc x y) := by
  have hs : Icc x y ⊆ Ici (1 : ℝ) := fun _ ht => hx.trans ht.1
  have hi : IntegrableOn φ (Icc x y) :=
    (hw.2.mono hs).integrableOn_isCompact isCompact_Icc
  have hc : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Icc x y) :=
    (continuousOn_id.pow 2).inv₀ fun _ ht =>
      pow_ne_zero _ (zero_lt_one.trans_le (hs ht)).ne'
  simp only [div_eq_mul_inv]
  exact hi.mul_continuousOn hc isCompact_Icc

private theorem weight_block_upper (hw : IsWeight φ) {x y : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∫ t in Icc x y, ‖φ t / t ^ 2‖) ≤ φ y / x := by
  obtain ⟨hi, he⟩ := weight_const_mass (φ y) (zero_lt_one.trans_le hx)
  refine le_trans ?_ (le_of_eq he)
  calc
    _ ≤ ∫ t in Icc x y, φ y / t ^ 2 := by
      refine setIntegral_mono_on (weight_compact hw hx).norm
        (hi.mono_set Icc_subset_Ici_self) measurableSet_Icc ?_
      intro t ht
      have ht' := hx.trans ht.1
      rw [Real.norm_of_nonneg (div_nonneg (hw.1 t ht') (sq_nonneg t))]
      exact div_le_div_of_nonneg_right (hw.2 ht' hy ht.2) (sq_nonneg t)
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun t =>
      div_nonneg (hw.1 y hy) (sq_nonneg t)) (Eventually.of_forall fun _ ht => ht.1)

theorem finiteWeight_iff_sampling (hw : IsWeight φ) (hR : 1 ≤ R) (ha : 1 < a) :
    FiniteWeight φ ↔ Summable (fun j => φ (scale R a j) / scale R a j) := by
  constructor
  · exact fun h => (sampling_bound hw.1 hw.2 h hR ha 0).1
  intro hs
  let s (j : ℕ) := Icc (scale R a j) (scale R a (j+1))
  have hR0 := zero_lt_one.trans_le hR
  have hcover : Ici R ⊆ ⋃ j, s j := by
    intro x hx
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hR0).mpr hx) ha
    exact mem_iUnion.mpr ⟨j, (le_div_iff₀' hR0).mp hj, ((div_lt_iff₀' hR0).mp hj').le⟩
  have hsum : Summable (fun j => φ (scale R a (j+1)) / scale R a j) := by
    refine (((summable_nat_add_iff 1).mpr hs).mul_left a).congr ?_
    intro j
    rw [scale_succ R a j]
    have ha0 := zero_lt_one.trans ha
    field_simp
  have hi : IntegrableOn (fun t => φ t / t^2) (Ici R) := by
    refine IntegrableOn.mono_set ?_ hcover
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun j => weight_compact hw (one_le_scale hR ha j)) ?_
    exact hsum.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => weight_block_upper hw (one_le_scale hR ha j) (one_le_scale hR ha (j+1)))
  exact ((weight_compact hw (y := R) le_rfl).union hi).mono_set fun t ht =>
    (le_total t R).imp_left fun h => ⟨ht,h⟩

theorem wait_dominates_augmented (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (k : ℕ) :
    ∀ᶠ R in atTop, ∀ j, augmented φ (scale R a (j+k)) ≤ wait φ a k R j := by
  have ht := (tendsto_tail (augmented_integrable hf)).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht] with R hR hI j
  let x := scale R a (j+k)
  have hx : 1 ≤ x := one_le_scale hR ha _
  have hi := tail_antitoneOn (augmented_pos hw.1) (augmented_integrable hf)
    hR hx (le_scale hR ha _)
  have hs : Real.sqrt (tail (augmented φ) x) ≤ 1 :=
    (Real.sqrt_le_sqrt (hi.trans hI)).trans_eq Real.sqrt_one
  exact (augmented_le_boost hw hf hx le_rfl).trans
    (mul_le_of_le_one_left (wait_pos hw.1 hf ha k hR j).le hs)

/-- A phase estimate with a quadratic loss in the waiting time cannot be
made small. The obstruction already occurs for a weight identically zero. -/
theorem wait_quadratic_lower (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (k : ℕ) :
    ∀ᶠ R in atTop, ∀ j, scale R a j ^ (1/3 : ℝ) ≤ wait φ a k R j ^ 2 / scale R a j := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), wait_dominates_augmented hw hf ha k]
    with R hR h j
  have hx := scale_pos hR ha j
  have hu := one_le_scale hR ha (j+k)
  have hb : scale R a j ^ (2/3 : ℝ) ≤ wait φ a k R j :=
    (Real.rpow_le_rpow hx.le (scale_mono hR ha (Nat.le_add_right j k)) (by norm_num)).trans
      ((le_add_of_nonneg_left (hw.1 _ hu)).trans (h j))
  calc
    _ = (scale R a j ^ (2/3 : ℝ)) ^ 2 / scale R a j := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_sub_one hx.ne']
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hb 2) hx.le

theorem wait_quadratic_diverges (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (k : ℕ) (K : ℝ) :
    ∀ᶠ R in atTop, ∀ j, K ≤ wait φ a k R j ^ 2 / scale R a j := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 3)).eventually
    (eventually_ge_atTop K)
  filter_upwards [eventually_ge_atTop (1 : ℝ), wait_quadratic_lower hw hf ha k, ht]
    with R hR h hk j
  exact le_trans hk ((Real.rpow_le_rpow (zero_le_one.trans hR) (le_scale hR ha j)
    (by norm_num : (0:ℝ) ≤ 1 / 3)).trans (h j))

/-- An exact criterion for the existence of schedules with (W1) and (W2)
that dominate the full weight at every generation, with a fixed look-ahead. -/
theorem finiteWeight_iff_schedule (hw : IsWeight φ) (ha : 1 < a) (k : ℕ) :
    FiniteWeight φ ↔ ∃ H : ℝ → ℕ → ℝ,
      (∀ᶠ R in atTop, StageWeight.Waits a R (H R) ∧
        ∀ j, φ (scale R a (j+k)) ≤ H R j) ∧
      Tendsto (fun R => StageWeight.budget a R (H R)) atTop (𝓝 0) := by
  constructor
  · intro hf
    refine ⟨wait φ a k, ?_, wait_W2 hw.1 hw.2 hf ha k⟩
    filter_upwards [wait_schedule hw hf ha k, wait_dominates_augmented hw hf ha k]
      with R h hm
    refine ⟨h, fun j => ?_⟩
    exact (le_add_of_nonneg_right
      (Real.rpow_nonneg (scale_pos h.scale ha (j+k)).le (2/3:ℝ))).trans (hm j)
  · rintro ⟨H,h,_⟩
    obtain ⟨R,hR,hm⟩ := h.exists
    apply (finiteWeight_iff_sampling hw hR.scale ha).mpr
    refine hR.finite.of_nonneg_of_le
      (fun j => div_nonneg (hw.1 _ (one_le_scale hR.scale ha j)) (scale_pos hR.scale ha j).le) ?_
    intro j
    exact div_le_div_of_nonneg_right
      ((hw.2 (one_le_scale hR.scale ha _) (one_le_scale hR.scale ha _)
        (scale_mono hR.scale ha (Nat.le_add_right j k))).trans (hm j))
      (scale_pos hR.scale ha _).le

end Kirchhoff.Weights
