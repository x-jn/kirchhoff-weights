module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dependence of the passive period transfer on frequency

The Peano--Baker series is built with the frequency factored out of every
integral. Its coefficients have a factorial bound on the whole time interval.
The two solution columns have Wronskian one. The coefficient of order two in
their trace detects all positive continuous coefficients on nontrivial periods.
-/

noncomputable section

namespace Kirchhoff.Cascade.Hill

open Filter Set MeasureTheory
open scoped Topology Interval

/-- Coefficients of the solution column with initial value `z`. -/
def term (c : ℝ → ℝ) (z : ℝ × ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0 => fun _ => z
  | n + 1 => fun t =>
    (∫ s in (0 : ℝ)..t, (term c z n s).2,
     ∫ s in (0 : ℝ)..t, -c s * (term c z n s).1)

/-- The trace coefficients for the period from time zero to `T`. -/
def coefficient (c : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  (term c (1, 0) n T).1 + (term c (0, 1) n T).2

/-- Trace of the period transfer. `trace_equals` identifies this series with the ODE. -/
def trace (c : ℝ → ℝ) (T : ℝ) : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum (coefficient c T)

variable {c : ℝ → ℝ} {T M t : ℝ}

private lemma bound (hc : ContinuousOn c (Icc 0 T)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖c t‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max 1 C, le_max_left .., fun t ht => (hC t ht).trans (le_max_right ..)⟩

private lemma integral_bound {f : ℝ → ℝ} {D : ℝ} {n : ℕ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ D * s ^ n) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ D * (t ^ (n+1) / (n + 1 : ℝ)) := by
  have hi : IntervalIntegrable (fun s : ℝ => D * s ^ n) volume 0 t :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hf) hi
  simpa only [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero] using h

/-- Factorial estimates use the max norm, making the generator bound `max 1 |c|`. -/
theorem term_bound (hM : 1 ≤ M) (hc : ∀ s ∈ Icc 0 T, ‖c s‖ ≤ M)
    (z : ℝ × ℝ) (n : ℕ) (ht : t ∈ Icc 0 T) :
    ‖term c z n t‖ ≤ ‖z‖ * ((M * t) ^ n / (n.factorial : ℝ)) := by
  have hM' : 0 ≤ M := zero_le_one.trans hM
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    let D := ‖z‖ * M ^ (n+1) / (n.factorial : ℝ)
    have hD (s : ℝ) (hs : s ∈ Ioc 0 t) :
        M * ‖term c z n s‖ ≤ D * s ^ n := by
      have h := ih ⟨hs.1.le, hs.2.trans ht.2⟩
      refine (mul_le_mul_of_nonneg_left h hM').trans_eq ?_
      unfold D
      rw [mul_pow, pow_succ]
      ring
    have hfac : D * (t ^ (n+1) / (n + 1 : ℝ)) =
        ‖z‖ * ((M * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      unfold D
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, div_mul_eq_div_div]
      ring
    rw [term, Prod.norm_mk, ← hfac]
    refine max_le (integral_bound ht.1 ?_) (integral_bound ht.1 ?_)
    · intro s hs
      exact (norm_snd_le _).trans ((le_mul_of_one_le_left (norm_nonneg _) hM).trans (hD s hs))
    · intro s hs
      rw [norm_mul, norm_neg]
      exact (mul_le_mul (hc s ⟨hs.1.le, hs.2.trans ht.2⟩) (norm_fst_le _)
        (norm_nonneg _) hM').trans (hD s hs)

/-- In particular the trace series has infinite radius of convergence. -/
theorem radius (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T) :
    (FormalMultilinearSeries.ofScalars ℝ (coefficient c T)).radius = ⊤ := by
  obtain ⟨M, hM, hMc⟩ := bound hc
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (M * T * r)).mul_left 2)
    fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (by positivity)]
  have hcol (z : ℝ × ℝ) (hz : ‖z‖ = 1) :
      ‖term c z n T‖ ≤ (M * T) ^ n / (n.factorial : ℝ) := by
    simpa only [hz, one_mul] using term_bound hM hMc z n (right_mem_Icc.mpr hT.le)
  have h : ‖coefficient c T n‖ ≤ 2 * ((M * T) ^ n / (n.factorial : ℝ)) := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_fst_le _).trans (hcol (1, 0) (by simp [Prod.norm_mk])))
      ((norm_snd_le _).trans (hcol (0, 1) (by simp [Prod.norm_mk]))))
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg r.coe_nonneg n)).trans_eq ?_
  rw [mul_pow (M * T)]
  ring

theorem powerSeries (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T) :
    HasFPowerSeriesOnBall (trace c T) (FormalMultilinearSeries.ofScalars ℝ (coefficient c T))
      0 ⊤ := by
  have h := radius hc hT
  have h' := (FormalMultilinearSeries.ofScalars ℝ (coefficient c T)).hasFPowerSeriesOnBall
    (by rw [h]; exact ENNReal.zero_lt_top)
  rw [h] at h'
  exact h'

theorem analytic (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T) :
    AnalyticOnNhd ℝ (trace c T) univ := by
  intro x _
  exact (powerSeries hc hT).analyticAt_of_mem (by simp)

@[simp] theorem coefficient_zero (c : ℝ → ℝ) (T : ℝ) : coefficient c T 0 = 2 := by
  norm_num [coefficient, term]

@[simp] theorem coefficient_one (c : ℝ → ℝ) (T : ℝ) : coefficient c T 1 = 0 := by
  simp [coefficient, term]

@[simp] theorem coefficient_three (c : ℝ → ℝ) (T : ℝ) : coefficient c T 3 = 0 := by
  simp [coefficient, term]

private lemma primitive_continuous {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (hT : 0 ≤ T) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval'
    (hg.intervalIntegrable_of_Icc (μ := volume) hT) left_mem_uIcc

private lemma primitive_deriv {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, g s) (g t) t := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · exact (hg.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  · exact hg.continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- The two diagonal terms of order two combine by integration by parts. -/
theorem coefficient_two (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T) :
    coefficient c T 2 = -T * ∫ t in (0 : ℝ)..T, c t := by
  let F := fun t => ∫ s in (0 : ℝ)..t, c s
  have hF : ContinuousOn F (Icc 0 T) := primitive_continuous hc hT.le
  have hA : ContinuousOn (fun t => F t + t * c t) (Icc 0 T) :=
    hF.add (continuousOn_id.mul hc)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (continuousOn_id.mul hF) (f' := fun t => F t + t * c t)
    (fun t ht => by simpa [F] using! (hasDerivAt_id t).mul (primitive_deriv hc ht))
    (hA.intervalIntegrable_of_Icc hT.le)
  rw [intervalIntegral.integral_add (hF.intervalIntegrable_of_Icc hT.le)
    ((show ContinuousOn (fun t => t * c t) (Icc 0 T) from continuousOn_id.mul hc).intervalIntegrable_of_Icc hT.le)] at h
  simp only [coefficient, term, mul_one, intervalIntegral.integral_neg, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, neg_mul]
  simp only [F, Pi.mul_apply, id_eq, zero_mul, sub_zero] at h
  simpa only [mul_comm, neg_mul, neg_add] using congrArg Neg.neg h

theorem not_constant (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T)
    (hp : ∀ t ∈ Icc 0 T, 0 < c t) (y : ℝ) : trace c T ≠ fun _ => y := by
  intro heq
  have h := (powerSeries hc hT).hasFPowerSeriesAt
  rw [heq] at h
  have hs := h.eq_formalMultilinearSeries hasFPowerSeriesAt_const
  have h2 : coefficient c T 2 = 0 := by
    rw [← FormalMultilinearSeries.ofScalars_eq_zero ℝ, hs]
    exact constFormalMultilinearSeries_apply_of_ne_zero (by decide)
  have hi := intervalIntegral.integral_pos hT hc (fun x hx => (hp x ⟨hx.1.le, hx.2⟩).le)
    ⟨T, right_mem_Icc.mpr hT.le, hp T (right_mem_Icc.mpr hT.le)⟩
  rw [coefficient_two hc hT] at h2
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hT) hi).ne h2

theorem level_countable (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T)
    (hp : ∀ t ∈ Icc 0 T, 0 < c t) (y : ℝ) :
    Set.Countable {ρ : ℝ | trace c T ρ = y} := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro x _
  by_contra h
  exact not_constant hc hT hp y ((analytic hc hT).eq_of_frequently_eq
    analyticOnNhd_const (z₀ := x) (frequently_iff_neBot.mpr ⟨h⟩))

/-- Resonances for a fixed positive time and positive coefficient are countable. -/
theorem resonant_countable (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T)
    (hp : ∀ t ∈ Icc 0 T, 0 < c t) :
    Set.Countable {ρ : ℝ | ∃ q : ℚ, trace c T ρ = 2 * Real.cos (Real.pi * (q : ℝ))} := by
  simpa only [Set.ofPred_exists] using
    Set.countable_iUnion fun q : ℚ => level_countable hc hT hp (2 * Real.cos (Real.pi * (q : ℝ)))

section Measurability

variable {B : Type*} [MeasurableSpace B]

private lemma measurable_interval {f : B → ℝ → ℝ} {a b : B → ℝ}
    (hf : Measurable (Function.uncurry f)) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p => ∫ s in a p..b p, f p s) := by
  have hset (l u : B → ℝ) (hl : Measurable l) (hu : Measurable u) :
      Measurable (fun p => ∫ s in Ioc (l p) (u p), f p s) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    refine (StronglyMeasurable.integral_prod_right (ν := volume)
      (f := fun p s => (Ioc (l p) (u p)).indicator (f p) s) ?_).measurable
    apply Measurable.stronglyMeasurable
    change Measurable ({x : B × ℝ | l x.1 < x.2 ∧ x.2 ≤ u x.1}.indicator
      (Function.uncurry f))
    exact hf.indicator ((measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst)))
  exact (hset a b ha hb).sub (hset b a hb ha)

private lemma measurable_term {c : B → ℝ → ℝ} (hc : Measurable (Function.uncurry c))
    {z : B → ℝ × ℝ} (hz : Measurable z) (n : ℕ) :
    Measurable (fun p : B × ℝ => term (c p.1) (z p.1) n p.2) := by
  induction n with
  | zero => exact hz.comp measurable_fst
  | succ n ih =>
    have hm : Measurable (fun q : (B × ℝ) × ℝ => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    simp only [term]
    refine Measurable.prodMk ?_ ?_
    · exact measurable_interval (B := B × ℝ) (a := fun _ => 0) (b := Prod.snd)
        (f := fun (p : B × ℝ) s => (term (c p.1) (z p.1) n s).2)
        (ih.snd.comp hm) measurable_const measurable_snd
    · exact measurable_interval (B := B × ℝ) (a := fun _ => 0) (b := Prod.snd)
        (f := fun (p : B × ℝ) s => -c p.1 s * (term (c p.1) (z p.1) n s).1)
        ((hc.comp hm).neg.mul (ih.fst.comp hm)) measurable_const measurable_snd

/-- The time, coefficient and frequency may vary jointly with external parameters.
This allows testing the trace before fixing the remaining frequency factors. -/
theorem measurable_trace {c : B → ℝ → ℝ} {T ρ : B → ℝ}
    (hc : Measurable (Function.uncurry c)) (hT : Measurable T) (hρ : Measurable ρ) :
    Measurable (fun b => trace (c b) (T b) (ρ b)) := by
  simp_rw [trace, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
  refine Measurable.tsum (fun n => Measurable.mul ?_ (hρ.pow_const n))
  exact (((measurable_term hc (z := fun _ => (1, 0)) measurable_const n).fst).add
    ((measurable_term hc (z := fun _ => (0, 1)) measurable_const n).snd)).comp (measurable_id.prodMk hT)

end Measurability

/-- The trace expansion with the fourth-order error valid at zero frequency. -/
theorem expansion (hc : ContinuousOn c (Icc 0 T)) (hT : 0 < T) :
    (fun ρ => trace c T ρ - (2 - ρ ^ 2 * T * ∫ s in (0 : ℝ)..T, c s)) =O[𝓝 0]
      fun ρ : ℝ => ‖ρ‖ ^ 4 := by
  have hp (ρ : ℝ) :
      (FormalMultilinearSeries.ofScalars ℝ (coefficient c T)).partialSum 4 ρ =
        2 - ρ ^ 2 * T * ∫ s in (0 : ℝ)..T, c s := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      coefficient_two hc hT]
    ring
  simpa only [zero_add, hp] using (powerSeries hc hT).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4

/-! ## Identification with the two real ODE columns -/

/-- The frequency-independent generator. -/
def generator (c : ℝ → ℝ) (s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c s) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem generator_apply (c : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    generator c s z = (z.2, -c s * z.1) := rfl

private lemma generator_bound (hM : 1 ≤ M) (hc : ‖c t‖ ≤ M) (z : ℝ × ℝ) :
    ‖generator c t z‖ ≤ M * ‖z‖ := by
  rw [generator_apply, Prod.norm_mk, norm_mul, norm_neg]
  exact max_le ((norm_snd_le _).trans (le_mul_of_one_le_left (norm_nonneg _) hM))
    (mul_le_mul hc (norm_fst_le _) (norm_nonneg _) (zero_le_one.trans hM))

theorem term_continuous (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T)
    (z : ℝ × ℝ) (n : ℕ) : ContinuousOn (term c z n) (Icc 0 T) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact (primitive_continuous ih.snd hT).prodMk
      (primitive_continuous (hc.neg.mul ih.fst) hT)

theorem term_deriv (hc : ContinuousOn c (Icc 0 T))
    (z : ℝ × ℝ) (n : ℕ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (term c z (n + 1)) (generator c t (term c z n t)) t := by
  have h := term_continuous hc (ht.1.le.trans ht.2.le) z n
  exact (primitive_deriv h.snd ht).prodMk (primitive_deriv (hc.neg.mul h.fst) ht)

/-- The solution issued from an arbitrary initial pair. -/
def column (c : ℝ → ℝ) (ρ : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ∑' n : ℕ, ρ ^ n • term c z n t

private lemma column_bound (hM : 1 ≤ M) (hc : ∀ s ∈ Icc 0 T, ‖c s‖ ≤ M)
    (ρ : ℝ) (z : ℝ × ℝ) (n : ℕ) (ht : t ∈ Icc 0 T) :
    ‖ρ ^ n • term c z n t‖ ≤ ‖z‖ * ((‖ρ‖ * (M * T)) ^ n / (n.factorial : ℝ)) := by
  have hM' : 0 ≤ M := zero_le_one.trans hM
  rw [norm_smul, norm_pow]
  calc
    _ ≤ ‖ρ‖ ^ n * (‖z‖ * ((M * t) ^ n / (n.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (term_bound hM hc z n ht) (by positivity)
    _ = ‖z‖ * ((‖ρ‖ * (M * t)) ^ n / (n.factorial : ℝ)) := by rw [mul_pow ‖ρ‖]; ring
    _ ≤ _ := by
      have ht' : 0 ≤ t := ht.1
      gcongr
      exact ht.2

theorem column_summable (hc : ContinuousOn c (Icc 0 T))
    (ρ : ℝ) (z : ℝ × ℝ) (ht : t ∈ Icc 0 T) :
    Summable (fun n : ℕ => ρ ^ n • term c z n t) := by
  obtain ⟨M, hM, hMc⟩ := bound hc
  exact .of_norm_bounded ((Real.summable_pow_div_factorial (‖ρ‖ * (M * T))).mul_left ‖z‖)
    fun n => column_bound hM hMc ρ z n ht

theorem column_continuous (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T)
    (ρ : ℝ) (z : ℝ × ℝ) : ContinuousOn (column c ρ z) (Icc 0 T) := by
  obtain ⟨M, hM, hMc⟩ := bound hc
  exact continuousOn_tsum (f := fun (n : ℕ) (s : ℝ) => ρ ^ n • term c z n s)
    (fun n => (continuousOn_const (c := ρ ^ n)).smul (term_continuous hc hT z n))
    ((Real.summable_pow_div_factorial (‖ρ‖ * (M * T))).mul_left ‖z‖)
    fun n _ ht => column_bound hM hMc ρ z n ht

@[simp] theorem column_zero (c : ℝ → ℝ) (ρ : ℝ) (z : ℝ × ℝ) :
    column c ρ z 0 = z := by
  rw [column, tsum_eq_single 0]
  · simp [term]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [term]

/-- Differentiate the series term by term on the open time interval, using
the same factorial bound for the shifted series of derivatives. -/
theorem column_deriv (hc : ContinuousOn c (Icc 0 T)) (ρ : ℝ) (z : ℝ × ℝ)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (column c ρ z) ((ρ • generator c t) (column c ρ z t)) t := by
  obtain ⟨M, hM, hMc⟩ := bound hc
  have hM' : 0 ≤ M := zero_le_one.trans hM
  let g := fun (n : ℕ) (s : ℝ) => ρ ^ (n+1) • term c z (n+1) s
  let g' := fun (n : ℕ) (s : ℝ) => (ρ • generator c s) (ρ ^ n • term c z n s)
  have hd (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (g n) (g' n s) s := by
    change HasDerivAt (g n) (ρ • generator c s (ρ ^ n • term c z n s)) s
    rw [map_smul, smul_smul, ← pow_succ']
    exact (term_deriv hc z n hs).const_smul (ρ ^ (n+1))
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ‖g' n s‖ ≤ ‖ρ‖ * M * (‖z‖ * ((‖ρ‖ * (M * T)) ^ n / (n.factorial : ℝ))) := by
    have hs' := Ioo_subset_Icc_self hs
    rw [show g' n s = ρ • generator c s (ρ ^ n • term c z n s) from rfl, norm_smul,
      mul_assoc ‖ρ‖]
    exact mul_le_mul_of_nonneg_left ((generator_bound hM (hMc s hs') _).trans
      (mul_le_mul_of_nonneg_left (column_bound hM hMc ρ z n hs') hM')) (norm_nonneg _)
  have hu := ((Real.summable_pow_div_factorial (‖ρ‖ * (M * T))).mul_left ‖z‖).mul_left (‖ρ‖ * M)
  have ht' := Ioo_subset_Icc_self ht
  have ht0 : Summable (fun n => g n t) :=
    (summable_nat_add_iff 1).mpr (column_summable hc ρ z ht')
  have h := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    isPreconnected_Ioo hd hbound ht ht0 ht
  have hs : (∑' n, g' n t) = (ρ • generator c t) (column c ρ z t) :=
    ((ρ • generator c t).map_tsum (column_summable hc ρ z ht')).symm
  rw [hs] at h
  refine (h.const_add z).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  simpa only [column, g, term, pow_zero, one_smul] using
    (column_summable hc ρ z hs).tsum_eq_zero_add


/-- A passive column on a closed time interval, with the derivative in
the interior written in the original phase variables. -/
structure Solves (c : ℝ → ℝ) (T ρ : ℝ) (u : ℝ → ℝ × ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 T)
  x' : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => (u r).1) (ρ * (u t).2) t
  v' : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => (u r).2) (-ρ * c t * (u t).1) t

theorem column_solves (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T)
    (ρ : ℝ) (z : ℝ × ℝ) : Solves c T ρ (column c ρ z) := by
  refine ⟨column_continuous hc hT ρ z, ?_, ?_⟩
  · intro s hs
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (column_deriv hc ρ z hs)
  · intro s hs
    rw [show -ρ * c s * (column c ρ z s).1 = ρ * (-c s * (column c ρ z s).1) from by ring]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (column_deriv hc ρ z hs)

variable {ρ : ℝ} {u w : ℝ → ℝ × ℝ}

/-- Symplectic area in unscaled coordinates. -/
def wedge (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

theorem Solves.wedge_eq (hu : Solves c T ρ u) (hw : Solves c T ρ w) (ht : t ∈ Icc 0 T) :
    wedge (u t) (w t) = wedge (u 0) (w 0) := by
  have he : ContinuousOn (fun s => wedge (u s) (w s)) (Icc 0 T) :=
    (hu.cont.fst.mul hw.cont.snd).sub (hu.cont.snd.mul hw.cont.fst)
  have hD (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (fun r => wedge (u r) (w r)) 0 s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have h := ((hu.x' s hs').mul (hw.v' s hs')).sub ((hu.v' s hs').mul (hw.x' s hs'))
    exact h.congr_deriv (by ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (he.mono (Icc_subset_Icc le_rfl ht.2)) (f' := fun _ => 0) hD intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using hi.symm)

theorem determinant_one (hc : ContinuousOn c (Icc 0 T))
    (ρ : ℝ) (ht : t ∈ Icc 0 T) :
    wedge (column c ρ (1, 0) t) (column c ρ (0, 1) t) = 1 := by
  have hT := ht.1.trans ht.2
  rw [(column_solves hc hT ρ (1, 0)).wedge_eq (column_solves hc hT ρ (0, 1)) ht]
  simp [wedge]


private lemma expand_in_basis (a b z : ℝ × ℝ) :
    wedge a b • z = wedge z b • a + wedge a z • b := by
  ext <;> simp [wedge] <;> ring

/-- Every solution is given by linear combination of the two canonical columns.
The Wronskian argument avoids an auxiliary existence hypothesis for a flow. -/
theorem Solves.represent (hu : Solves c T ρ u) (hc : ContinuousOn c (Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    u t = (u 0).1 • column c ρ (1, 0) t + (u 0).2 • column c ρ (0, 1) t := by
  have hT := ht.1.trans ht.2
  have h := expand_in_basis (column c ρ (1, 0) t) (column c ρ (0, 1) t) (u t)
  rw [determinant_one hc ρ ht, one_smul, hu.wedge_eq (column_solves hc hT ρ (0, 1)) ht,
    (column_solves hc hT ρ (1, 0)).wedge_eq hu ht, column_zero, column_zero] at h
  simpa [wedge] using h

theorem Solves.unique (hu : Solves c T ρ u) (hw : Solves c T ρ w)
    (hc : ContinuousOn c (Icc 0 T)) (hi : u 0 = w 0) : Set.EqOn u w (Icc 0 T) := by
  intro s hs
  rw [hu.represent hc hs, hw.represent hc hs, hi]

theorem column_trace (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) :
    trace c T ρ = (column c ρ (1, 0) T).1 + (column c ρ (0, 1) T).2 := by
  have ha := (column_summable hc ρ (1, 0) (right_mem_Icc.mpr hT)).hasSum.mapL
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hb := (column_summable hc ρ (0, 1) (right_mem_Icc.mpr hT)).hasSum.mapL
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [trace, FormalMultilinearSeries.ofScalars_sum_eq]
  refine Eq.trans ?_ (ha.add hb).tsum_eq
  refine tsum_congr fun n => ?_
  simp [coefficient, mul_comm, mul_add]

/-- Identification with the trace of any actual fundamental solution with
identity initial data. Only interior derivatives and endpoint continuity are used. -/
theorem trace_equals (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T)
    (hu : Solves c T ρ u) (hw : Solves c T ρ w) (hu0 : u 0 = (1, 0)) (hw0 : w 0 = (0, 1)) :
    trace c T ρ = (u T).1 + (w T).2 := by
  have hs := right_mem_Icc.mpr hT
  rw [column_trace hc hT, hu.unique (column_solves hc hT ρ (1, 0)) hc
    (hu0.trans (column_zero ..).symm) hs, hw.unique (column_solves hc hT ρ (0, 1)) hc
    (hw0.trans (column_zero ..).symm) hs]


/-- An actual trajectory given by scalar derivative hypotheses defines a
solution column without any choice of continuation outside the period. -/
theorem solves_of_deriv {x v : ℝ → ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (ρ * v t) t)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (-ρ * c t * x t) t) :
    Solves c T ρ (fun s => (x s, v s)) := by
  refine ⟨fun t ht => ((hx t ht).prodMk (hv t ht)).continuousAt.continuousWithinAt,
    fun t ht => hx t (Ioo_subset_Icc_self ht), fun t ht => hv t (Ioo_subset_Icc_self ht)⟩

private lemma closed_deriv {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s) (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt f (g t) (Icc 0 T) t := by
  have diff : DifferentiableOn ℝ f (Ioo 0 T) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  rcases ht.1.eq_or_lt with h | h
  · subst t
    refine (hasDerivWithinAt_Ici_of_tendsto_deriv diff
      ((hf 0 (left_mem_Icc.mpr hT.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hT) ?_).mono
      Icc_subset_Ici_self
    have hlim := (hg 0 (left_mem_Icc.mpr hT.le)).mono_of_mem_nhdsWithin
      (show Icc 0 T ∈ 𝓝[>] (0 : ℝ) from mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)
    refine hlim.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs using (hd s hs).deriv.symm
  rcases ht.2.eq_or_lt with h' | h'
  · subst t
    refine (hasDerivWithinAt_Iic_of_tendsto_deriv diff
      ((hf T (right_mem_Icc.mpr hT.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hT) ?_).mono
      Icc_subset_Iic_self
    have hlim := (hg T (right_mem_Icc.mpr hT.le)).mono_of_mem_nhdsWithin
      (show Icc 0 T ∈ 𝓝[<] T from mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self)
    refine hlim.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs using (hd s hs).deriv.symm
  exact (hd t ⟨h, h'⟩).hasDerivWithinAt

/-- With continuous coefficient, the one-sided derivatives extend to both
ends of the closed period interval. -/
theorem Solves.on_closed (hu : Solves c T ρ u) (hc : ContinuousOn c (Icc 0 T))
    (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (u s).1) (ρ * (u t).2) (Icc 0 T) t ∧
    HasDerivWithinAt (fun s => (u s).2) (-ρ * c t * (u t).1) (Icc 0 T) t := by
  exact ⟨closed_deriv hu.cont.fst (continuousOn_const.mul hu.cont.snd) hu.x' hT ht,
    closed_deriv hu.cont.snd ((continuousOn_const.mul hc).mul hu.cont.fst) hu.v' hT ht⟩


/-! ## Matrix form of the period transfer -/

/-- The return from time zero to `T` in the original phase coordinates. -/
def transfer (c : ℝ → ℝ) (T ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(column c ρ (1, 0) T).1, (column c ρ (0, 1) T).1;
     (column c ρ (1, 0) T).2, (column c ρ (0, 1) T).2]

theorem det_transfer (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) :
    (transfer c T ρ).det = 1 := by
  rw [transfer, Matrix.det_fin_two_of, mul_comm (column c ρ (0, 1) T).1]
  exact determinant_one hc ρ (right_mem_Icc.mpr hT)

theorem trace_transfer (hc : ContinuousOn c (Icc 0 T)) (hT : 0 ≤ T) (ρ : ℝ) :
    (transfer c T ρ).trace = trace c T ρ := by
  rw [transfer, Matrix.trace_fin_two_of, column_trace hc hT]

theorem Solves.transfer_mulVec (hu : Solves c T ρ u) (hc : ContinuousOn c (Icc 0 T))
    (hT : 0 ≤ T) :
    (transfer c T ρ).mulVec ![(u 0).1, (u 0).2] = ![(u T).1, (u T).2] := by
  have h := hu.represent hc (right_mem_Icc.mpr hT)
  conv_rhs => rw [h]
  funext i
  fin_cases i <;> simp [transfer, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem measurable_column_joint {B : Type*} [MeasurableSpace B]
    {c : B → ℝ → ℝ} {T ρ : B → ℝ}
    (hc : Measurable (Function.uncurry c)) (hT : Measurable T) (hρ : Measurable ρ)
    {z : B → ℝ × ℝ} (hz : Measurable z) :
    Measurable (fun b => column (c b) (ρ b) (z b) (T b)) := by
  unfold column
  exact Measurable.tsum fun n =>
    (hρ.pow_const n).smul ((measurable_term hc hz n).comp (measurable_id.prodMk hT))


theorem measurable_column {B : Type*} [MeasurableSpace B]
    {c : B → ℝ → ℝ} {T ρ : B → ℝ}
    (hc : Measurable (Function.uncurry c)) (hT : Measurable T) (hρ : Measurable ρ)
    (z : ℝ × ℝ) :
    Measurable (fun b => column (c b) (ρ b) z (T b)) :=
  measurable_column_joint hc hT hρ (z := fun _ => z) measurable_const

theorem measurable_transfer {B : Type*} [MeasurableSpace B]
    {c : B → ℝ → ℝ} {T ρ : B → ℝ}
    (hc : Measurable (Function.uncurry c)) (hT : Measurable T) (hρ : Measurable ρ) :
    Measurable (fun b => transfer (c b) (T b) (ρ b)) := by
  rw [Matrix.measurable_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact (measurable_column hc hT hρ (1, 0)).fst
  · exact (measurable_column hc hT hρ (0, 1)).fst
  · exact (measurable_column hc hT hρ (1, 0)).snd
  · exact (measurable_column hc hT hρ (0, 1)).snd

end Kirchhoff.Cascade.Hill
