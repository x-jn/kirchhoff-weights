module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single contribution to the Denjoy–Carleman integral

For a positive quotient μ the positive part of log(t/μ) vanishes below μ.
The primitive on the remaining ray gives integrability and the exact mass
simultaneously. In particular the value is valid also when μ is below one.
-/

noncomputable section

namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology ENNReal

private theorem dc_log_mass {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => max 0 (Real.log (t / μ)) / t ^ 2) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), max 0 (Real.log (t / μ)) / t ^ 2) = 1 / μ := by
  let f (t : ℝ) := max 0 (Real.log (t / μ)) / t ^ 2
  let g (t : ℝ) := (Real.log μ - 1 - Real.log t) / t
  have hzero : ∀ t ∈ Ioc (0 : ℝ) μ, f t = 0 := by
    intro t ht
    have hlog := Real.log_nonpos (div_pos ht.1 hμ).le ((div_le_one hμ).2 ht.2)
    exact (congrArg (· / t ^ 2) (max_eq_left hlog)).trans (zero_div _)
  have hlo : IntegrableOn f (Ioc 0 μ) :=
    (integrableOn_congr_fun (g := fun _ => (0 : ℝ)) hzero measurableSet_Ioc).2
      integrableOn_zero
  have hd : ∀ t ∈ Ici μ, HasDerivAt g (f t) t := by
    intro t ht
    have ht0 := (hμ.trans_le ht).ne'
    have hlog := Real.log_nonneg ((one_le_div hμ).2 ht)
    have h := ((Real.hasDerivAt_log ht0).const_sub (Real.log μ - 1)).fun_div
      (hasDerivAt_id' t) ht0
    unfold f
    rw [max_eq_right hlog, Real.log_div ht0 hμ.ne']
    convert h using 1
    rw [neg_mul, inv_mul_cancel₀ ht0]
    ring
  have hn : ∀ t ∈ Ioi μ, 0 ≤ f t :=
    fun t _ => div_nonneg (le_max_left _ _) (sq_nonneg t)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hac : Tendsto (fun t : ℝ => (Real.log μ - 1) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [g, sub_div, id_eq, sub_zero] using
      hac.sub Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hhi := integrableOn_Ioi_deriv_of_nonneg' hd hn hg
  change IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = 1 / μ
  rw [← Ioc_union_Ioi_eq_Ioi hμ.le]
  refine ⟨hlo.union hhi, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hlo hhi,
    setIntegral_eq_zero_of_forall_eq_zero hzero, zero_add,
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hg]
  unfold g
  ring

/-- Absolute integrability on the full positive ray, including at zero. -/
theorem dc_log_integrable {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => max 0 (Real.log (t / μ)) / t ^ 2) (Ioi (0 : ℝ)) :=
  (dc_log_mass hμ).1

/-- The contribution of one positive quotient to the real integral. -/
theorem dc_log_integral {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0 : ℝ), max 0 (Real.log (t / μ)) / t ^ 2) = 1 / μ :=
  (dc_log_mass hμ).2

/-- Nonnegative version for summing over all quotients by Tonelli. -/
theorem dc_log_lintegral {μ : ℝ} (hμ : 0 < μ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (max 0 (Real.log (t / μ)) / t ^ 2)) =
      ENNReal.ofReal (1 / μ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (dc_log_integrable hμ) (Eventually.of_forall
    fun t => div_nonneg (le_max_left _ _) (sq_nonneg t)), dc_log_integral hμ]

end Kirchhoff.Weights
