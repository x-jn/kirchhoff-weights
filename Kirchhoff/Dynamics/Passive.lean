module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Passive oscillators and the two arc integrals

The phase coordinates are position and velocity divided by frequency. Time
is physical time. No periodicity is needed until the return and repetition
lemmas. Conservation of the Wronskian ensures the denominators needed
for the projection formula stay nonzero.
-/

noncomputable section

namespace Kirchhoff.Passive

open Set MeasureTheory

/-- An active pair, or a passive solution at the same frequency. -/
def Solves (h : ℝ) (c x v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ uIcc a b, HasDerivAt x (h * v t) t ∧ HasDerivAt v (-h * c t * x t) t

/-- The forced column has the extra term given by the derivative of the active pair. -/
def Forced (h : ℝ) (c x v y w : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ uIcc a b, HasDerivAt y (h * w t + h * v t) t ∧
    HasDerivAt w (-h * c t * y t - h * c t * x t) t

/-- Wronskian of two phase pairs. -/
def det (x v y w : ℝ → ℝ) (t : ℝ) : ℝ := x t * w t - v t * y t

/-- Coefficient of the first pair in the orthogonal decomposition of the second. -/
def parallelPart (x v y w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t * y t + v t * w t) / (x t ^ 2 + v t ^ 2)

def cDensity (h : ℝ) (c x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  h * (1 - c t) * (x t ^ 2 - v t ^ 2) / (x t ^ 2 + v t ^ 2) ^ 2

def dDensity (h : ℝ) (c x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  h * (v t ^ 2 + c t * x t ^ 2)

/-- The signed shear integral over a single arc or a full word. -/
def C (h : ℝ) (c x v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, cDensity h c x v t

/-- The integral of the positive density over a single arc or a full word. -/
def D (h : ℝ) (c x v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, dDensity h c x v t

/-- Used for a word with negative shear and positive action. -/
def K (h : ℝ) (c x v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  Real.sqrt (D h c x v a b / -C h c x v a b)

variable {h a b : ℝ} {c x v y w : ℝ → ℝ}

/-- Conversion of the physical derivative in the second-order formulation. -/
theorem solves_of_second_order (hh : h ≠ 0)
    (h₁ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ x t)
    (h₂ : ∀ t ∈ uIcc a b, HasDerivAt (deriv x) (-(h * h) * (c t * x t)) t) :
    Solves h c x (fun t => deriv x t / h) a b := by
  intro t ht
  constructor
  · convert (h₁ t ht).hasDerivAt using 1
    field_simp
  · convert (h₂ t ht).div_const h using 1
    field_simp

theorem Solves.continuous_x (q : Solves h c x v a b) : ContinuousOn x (uIcc a b) :=
  fun t ht => (q t ht).1.continuousAt.continuousWithinAt

theorem Solves.continuous_v (q : Solves h c x v a b) : ContinuousOn v (uIcc a b) :=
  fun t ht => (q t ht).2.continuousAt.continuousWithinAt

theorem Solves.restrict (q : Solves h c x v a b) {s t : ℝ}
    (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) : Solves h c x v s t :=
  fun z hz => q z (uIcc_subset_uIcc hs ht hz)

theorem continuousOn_cDensity (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b)
    (hr : ∀ t ∈ uIcc a b, x t ^ 2 + v t ^ 2 ≠ 0) :
    ContinuousOn (cDensity h c x v) (uIcc a b) := by
  have hx := q.continuous_x.pow 2
  have hv := q.continuous_v.pow 2
  exact ((continuousOn_const.mul (continuousOn_const.sub hc)).mul (hx.sub hv)).div
    ((hx.add hv).pow 2) (fun t ht => pow_ne_zero _ (hr t ht))

theorem continuousOn_dDensity (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b) :
    ContinuousOn (dDensity h c x v) (uIcc a b) :=
  continuousOn_const.mul ((q.continuous_v.pow 2).add (hc.mul (q.continuous_x.pow 2)))

/-! ## A uniform lower bound on the active pair -/

private theorem weighted_radius_mono (q : Solves h c x v a b)
    {M : ℝ} (hm : ∀ t ∈ uIcc a b, |h * (1 - c t)| ≤ M)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    MonotoneOn (fun t => s * (x t ^ 2 + v t ^ 2) * Real.exp (s * M * (t - b))) (uIcc a b) := by
  let f := fun t => s * (x t ^ 2 + v t ^ 2) * Real.exp (s * M * (t - b))
  let u := fun t => s * (h * (1 - c t))
  let f' := fun t => ((M + u t) * (x t + v t) ^ 2 + (M - u t) * (x t - v t) ^ 2) / 2 *
    Real.exp (s * M * (t - b))
  have hder (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt f (f' t) t := by
    obtain ⟨hx, hv⟩ := q t ht
    have hr := ((hx.fun_pow 2).fun_add (hv.fun_pow 2)).const_mul s
    have he := (((hasDerivAt_id' t).sub_const b).const_mul (s * M)).exp
    unfold f f' u
    convert hr.fun_mul he using 1
    rcases hs with rfl | rfl <;> norm_num <;> ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_uIcc a b) (HasDerivAt.continuousOn hder)
    (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have hu : |u t| ≤ M := by
    unfold u
    rcases hs with rfl | rfl <;> simpa using hm t (interior_subset ht)
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  have hl' : 0 ≤ M + u t := by linarith
  exact mul_nonneg (div_nonneg (add_nonneg (mul_nonneg hl' (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))) (by norm_num)) (Real.exp_pos _).le

/-- The same estimate holds for either orientation of an arc. Its constant only
depends on the coefficient and frequency, so one bound works on a compact family. -/
theorem radius_lower (q : Solves h c x v a b)
    {M : ℝ} (hm : ∀ t ∈ uIcc a b, |h * (1 - c t)| ≤ M) :
    (x a ^ 2 + v a ^ 2) * Real.exp (-M * |b - a|) ≤ x b ^ 2 + v b ^ 2 := by
  rcases le_total a b with hab | hba
  · have hp := weighted_radius_mono q hm (Or.inl rfl) left_mem_uIcc right_mem_uIcc hab
    rw [abs_of_nonneg (sub_nonneg.mpr hab), show -M * (b - a) = M * (a - b) by ring]
    simpa using hp
  · have hp := weighted_radius_mono q hm (Or.inr rfl) right_mem_uIcc left_mem_uIcc hba
    rw [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    simpa only [neg_one_mul, one_mul, sub_self, mul_zero, Real.exp_zero, mul_one, neg_mul,
      neg_le_neg_iff] using hp

/-- Preservation of nonvanishing without constructing a complementary column. -/
theorem radius_pos (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b)
    (hr : x a ^ 2 + v a ^ 2 ≠ 0) (t : ℝ) (ht : t ∈ uIcc a b) : 0 < x t ^ 2 + v t ^ 2 := by
  have hc' : ContinuousOn (fun s => |h * (1 - c s)|) (uIcc a b) :=
    (continuousOn_const.mul (continuousOn_const.sub hc)).abs
  obtain ⟨z, _, hz⟩ := isCompact_uIcc.exists_isMaxOn ⟨a, left_mem_uIcc⟩ hc'
  have hr' : 0 < x a ^ 2 + v a ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr.symm
  exact lt_of_lt_of_le (mul_pos hr' (Real.exp_pos _))
    (radius_lower (q.restrict left_mem_uIcc ht)
      (M := |h * (1 - c z)|) (fun _ hs => hz (uIcc_subset_uIcc left_mem_uIcc ht hs)))

/-! ## The passive determinant and the projection formula -/

theorem hasDerivAt_det (q : Solves h c x v a b) (u : Solves h c y w a b)
    {t : ℝ} (ht : t ∈ uIcc a b) : HasDerivAt (det x v y w) 0 t := by
  obtain ⟨hx, hv⟩ := q t ht
  obtain ⟨hy, hw⟩ := u t ht
  unfold det
  convert (hx.fun_mul hw).fun_sub (hv.fun_mul hy) using 1
  ring

theorem det_constant (q : Solves h c x v a b) (u : Solves h c y w a b) :
    det x v y w b = det x v y w a := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := det x v y w) (f' := fun _ => (0 : ℝ)) (a := a) (b := b)
    (fun _ ht => hasDerivAt_det q u ht) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at eq
  exact sub_eq_zero.mp eq.symm

theorem det_constant_at (q : Solves h c x v a b) (u : Solves h c y w a b)
    {t : ℝ} (ht : t ∈ uIcc a b) : det x v y w t = det x v y w a :=
  det_constant (q.restrict left_mem_uIcc ht) (u.restrict left_mem_uIcc ht)

/-- A single nonzero input determinant suffices for every projection on the arc. -/
theorem radius_ne_zero (q : Solves h c x v a b) (u : Solves h c y w a b)
    (hd : det x v y w a ≠ 0) (t : ℝ) (ht : t ∈ uIcc a b) : x t ^ 2 + v t ^ 2 ≠ 0 := by
  intro hz
  have hx : x t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v t)])
  have hv : v t = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x t)])
  apply hd
  rw [← det_constant_at q u ht]
  simp [det, hx, hv]

theorem hasDerivAt_parallelPart (q : Solves h c x v a b) (u : Solves h c y w a b)
    {t : ℝ} (ht : t ∈ uIcc a b) (hr : x t ^ 2 + v t ^ 2 ≠ 0) :
    HasDerivAt (parallelPart x v y w) (det x v y w a * cDensity h c x v t) t := by
  obtain ⟨hx, hv⟩ := q t ht
  obtain ⟨hy, hw⟩ := u t ht
  rw [← det_constant_at q u ht]
  unfold parallelPart cDensity det
  convert ((hx.fun_mul hy).fun_add (hv.fun_mul hw)).fun_div
    ((hx.fun_pow 2).fun_add (hv.fun_pow 2)) hr using 1
  norm_num
  ring

/-- The projection identity holds on open trajectories, before any sign restoration. -/
theorem projection_difference (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Solves h c y w a b)
    (hr : ∀ t ∈ uIcc a b, x t ^ 2 + v t ^ 2 ≠ 0) :
    det x v y w a * C h c x v a b = parallelPart x v y w b - parallelPart x v y w a := by
  unfold C
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_parallelPart q u ht (hr t ht))
    (continuousOn_const.mul (continuousOn_cDensity hc q hr)).intervalIntegrable

/-- Appendix B. Any passive input transverse to the active input can be used. -/
theorem C_eq_projection (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Solves h c y w a b) (hd : det x v y w a ≠ 0) :
    C h c x v a b = (parallelPart x v y w b - parallelPart x v y w a) / det x v y w a := by
  rw [eq_div_iff hd, mul_comm]
  exact projection_difference hc q u (radius_ne_zero q u hd)

/-- Section 1. The normalized perpendicular input has unit determinant and zero projection. -/
theorem C_eq_normalized (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Solves h c y w a b)
    (hr : x a ^ 2 + v a ^ 2 ≠ 0)
    (hy : y a = -v a / (x a ^ 2 + v a ^ 2)) (hw : w a = x a / (x a ^ 2 + v a ^ 2)) :
    C h c x v a b = parallelPart x v y w b := by
  have hd : det x v y w a = 1 := by
    unfold det
    rw [hy, hw]
    field_simp
    ring
  have hp : parallelPart x v y w a = 0 := by
    unfold parallelPart
    rw [hy, hw]
    ring
  rw [C_eq_projection hc q u (by rw [hd]; exact one_ne_zero), hd, hp, sub_zero, div_one]

/-! ## Construction of the passive column -/

/-- The perpendicular component has unit determinant. The derivative of its
longitudinal correction is exactly the shear density. -/
theorem normalized_companion (q : Solves h c x v a b)
    (hr : ∀ t ∈ uIcc a b, x t ^ 2 + v t ^ 2 ≠ 0)
    {A : ℝ → ℝ} (hA : ∀ t ∈ uIcc a b, HasDerivAt A (cDensity h c x v t) t) :
    Solves h c (fun t => -v t / (x t ^ 2 + v t ^ 2) + A t * x t)
      (fun t => x t / (x t ^ 2 + v t ^ 2) + A t * v t) a b := by
  intro t ht
  obtain ⟨hx, hv⟩ := q t ht
  have hdr := (hx.fun_pow 2).fun_add (hv.fun_pow 2)
  have hr' := hr t ht
  have ha := hA t ht
  unfold cDensity at ha
  constructor
  · convert (hv.fun_neg.fun_div hdr hr').fun_add (ha.fun_mul hx) using 1
    norm_num
    field_simp
    ring
  · convert (hx.fun_div hdr hr').fun_add (ha.fun_mul hv) using 1
    norm_num
    field_simp
    ring

theorem Solves.combine (q : Solves h c x v a b) (u : Solves h c y w a b) (p d : ℝ) :
    Solves h c (fun t => p * x t + d * y t) (fun t => p * v t + d * w t) a b := by
  intro t ht
  obtain ⟨hx, hv⟩ := q t ht
  obtain ⟨hy, hw⟩ := u t ht
  constructor
  · convert (hx.const_mul p).fun_add (hy.const_mul d) using 1
    ring
  · convert (hv.const_mul p).fun_add (hw.const_mul d) using 1
    ring

/-- Zero input forces the whole solution to vanish. -/
theorem Solves.zero_of_zero (q : Solves h c x v a b) (hc : ContinuousOn c (uIcc a b))
    (hx : x a = 0) (hv : v a = 0) (t : ℝ) (ht : t ∈ uIcc a b) :
    x t = 0 ∧ v t = 0 := by
  have hr : x t ^ 2 + v t ^ 2 = 0 := by
    by_contra h
    have hp := radius_pos (hc.mono (uIcc_subset_uIcc ht left_mem_uIcc))
      (q.restrict ht left_mem_uIcc) h a right_mem_uIcc
    simp [hx, hv] at hp
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v t)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x t)])⟩

theorem Solves.unique (q : Solves h c x v a b) (u : Solves h c y w a b)
    (hc : ContinuousOn c (uIcc a b)) (hx : x a = y a) (hv : v a = w a)
    (t : ℝ) (ht : t ∈ uIcc a b) : x t = y t ∧ v t = w t := by
  have hz := (q.combine u 1 (-1)).zero_of_zero hc (by simp [hx]) (by simp [hv]) t ht
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] using hz

/-- Construction on the full time axis by quadrature from one nonzero solution.
This applies to every passive initial value, including a dependent or zero one. -/
theorem exists_passive (hc : Continuous c)
    (q : ∀ t, HasDerivAt x (h * v t) t ∧ HasDerivAt v (-h * c t * x t) t)
    (hr : x a ^ 2 + v a ^ 2 ≠ 0) (Y W : ℝ) :
    ∃ y w : ℝ → ℝ, y a = Y ∧ w a = W ∧ ∀ b, Solves h c y w a b := by
  have q' (b : ℝ) : Solves h c x v a b := fun t _ => q t
  have hr' (t : ℝ) : x t ^ 2 + v t ^ 2 ≠ 0 :=
    (radius_pos hc.continuousOn (q' t) hr t right_mem_uIcc).ne'
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (q t).1.continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (q t).2.continuousAt
  have hd : Continuous (cDensity h c x v) :=
    ((continuous_const.mul (continuous_const.sub hc)).mul
      ((hx.pow 2).sub (hv.pow 2))).div (((hx.pow 2).add (hv.pow 2)).pow 2)
        (fun t => pow_ne_zero _ (hr' t))
  have hC (t : ℝ) : HasDerivAt (C h c x v a) (cDensity h c x v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable a t)
      (hd.stronglyMeasurableAtFilter volume _) hd.continuousAt
  let p := (x a * Y + v a * W) / (x a ^ 2 + v a ^ 2)
  let d := x a * W - v a * Y
  let U := fun t => -v t / (x t ^ 2 + v t ^ 2) + C h c x v a t * x t
  let V := fun t => x t / (x t ^ 2 + v t ^ 2) + C h c x v a t * v t
  refine ⟨fun t => p * x t + d * U t, fun t => p * v t + d * V t, ?_, ?_, ?_⟩
  · simp only [p, d, U, C, intervalIntegral.integral_same, zero_mul, add_zero]
    field_simp
    ring
  · simp only [p, d, V, C, intervalIntegral.integral_same, zero_mul, add_zero]
    field_simp
    ring
  · intro b
    have u : Solves h c U V a b :=
      normalized_companion (q' b) (fun t _ => hr' t) (fun t _ => hC t)
    exact (q' b).combine u p d

/-! ## The forced determinant and the direct integral -/

theorem hasDerivAt_neg_det (q : Solves h c x v a b) (u : Forced h c x v y w a b)
    {t : ℝ} (ht : t ∈ uIcc a b) :
    HasDerivAt (fun s => -det x v y w s) (dDensity h c x v t) t := by
  obtain ⟨hx, hv⟩ := q t ht
  obtain ⟨hy, hw⟩ := u t ht
  unfold det dDensity
  convert ((hx.fun_mul hw).fun_sub (hv.fun_mul hy)).neg using 1
  ring

/-- Section 1. A forced column with zero initial data gives the action at the endpoint. -/
theorem D_eq_forced (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Forced h c x v y w a b) (hy : y a = 0) (hw : w a = 0) :
    D h c x v a b = -det x v y w b := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => hasDerivAt_neg_det q u ht) (continuousOn_dDensity hc q).intervalIntegrable
  have hz : det x v y w a = 0 := by simp [det, hy, hw]
  simpa only [D, hz, neg_zero, sub_zero] using hh

theorem D_expand (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b) :
    D h c x v a b =
      h * ((∫ t in a..b, v t ^ 2) + ∫ t in a..b, c t * x t ^ 2) := by
  unfold D dDensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun t => v t ^ 2) (g := fun t => c t * x t ^ 2)
      (q.continuous_v.pow 2).intervalIntegrable
      (hc.mul (q.continuous_x.pow 2)).intervalIntegrable]

theorem product_difference (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b) :
    x b * v b - x a * v a =
      h * ((∫ t in a..b, v t ^ 2) - ∫ t in a..b, c t * x t ^ 2) := by
  have hprod (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => x s * v s) (h * (v t ^ 2 - c t * x t ^ 2)) t := by
    obtain ⟨hx, hv⟩ := q t ht
    convert hx.fun_mul hv using 1
    ring
  rw [← intervalIntegral.integral_sub (f := fun t => v t ^ 2) (g := fun t => c t * x t ^ 2)
    (q.continuous_v.pow 2).intervalIntegrable
    (hc.mul (q.continuous_x.pow 2)).intervalIntegrable,
    ← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (continuousOn_const.mul
    ((q.continuous_v.pow 2).sub (hc.mul (q.continuous_x.pow 2)))).intervalIntegrable).symm

/-- Appendix B. The boundary correction is essential on a nonperiodic arc. -/
theorem D_eq_direct (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b) :
    D h c x v a b =
      2 * h * (∫ t in a..b, c t * x t ^ 2) + (x b * v b - x a * v a) := by
  rw [D_expand hc q, product_difference hc q]
  ring

/-- Rewriting the action in terms of velocities on a signed return. -/
theorem D_eq_velocity (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b)
    {s : ℝ} (hs : s ^ 2 = 1) (hx : x b = s * x a) (hv : v b = s * v a) :
    D h c x v a b = 2 * h * (∫ t in a..b, v t ^ 2) := by
  have hprod := product_difference hc q
  rw [hx, hv, mul_mul_mul_comm, ← sq, hs, one_mul, sub_self] at hprod
  rw [D_expand hc q]
  linear_combination hprod

/-- Positivity follows already from a nonzero pair at the left endpoint. -/
theorem D_pos (hab : a < b) (hh : 0 < h) (hc : ContinuousOn c (uIcc a b))
    (hpos : ∀ t ∈ uIcc a b, 0 < c t) (q : Solves h c x v a b)
    (hnz : x a ^ 2 + v a ^ 2 ≠ 0) : 0 < D h c x v a b := by
  refine intervalIntegral.integral_pos hab ((continuousOn_dDensity hc q).mono
    (Icc_subset_uIcc)) ?_ ⟨a, left_mem_Icc.mpr hab.le, ?_⟩
  · intro t ht
    exact mul_nonneg hh.le (add_nonneg (sq_nonneg _)
      (mul_nonneg (hpos t (Icc_subset_uIcc (Ioc_subset_Icc_self ht))).le (sq_nonneg _)))
  · apply mul_pos hh
    by_cases hv : v a = 0
    · have hx : x a ≠ 0 := by
        intro hz
        exact hnz (by simp [hz, hv])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (hpos a left_mem_uIcc)
        (sq_pos_of_ne_zero hx))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv)
        (mul_nonneg (hpos a left_mem_uIcc).le (sq_nonneg _))

/-! ## Signed returns -/

/-- Restoring the return sign fixes the original pair. -/
theorem restored_pair {s : ℝ} (hs : s ^ 2 = 1) (hx : x b = s * x a) (hv : v b = s * v a) :
    s * x b = x a ∧ s * v b = v a := by
  rw [hx, hv, ← mul_assoc, ← sq, hs, one_mul, ← mul_assoc, ← sq, hs, one_mul]
  exact ⟨rfl, rfl⟩

/-- A general passive column changes by a shear after restoring the return sign. -/
theorem shear_arbitrary (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Solves h c y w a b)
    (hr : x a ^ 2 + v a ^ 2 ≠ 0) {s : ℝ} (hs : s ^ 2 = 1)
    (hx : x b = s * x a) (hv : v b = s * v a) :
    s * y b = y a + det x v y w a * C h c x v a b * x a ∧
    s * w b = w a + det x v y w a * C h c x v a b * v a := by
  have hproj := projection_difference hc q u (fun t ht => (radius_pos hc q hr t ht).ne')
  unfold parallelPart at hproj
  rw [hx, hv, mul_pow, mul_pow, hs, one_mul, one_mul, ← sub_div] at hproj
  have hdot := (div_eq_iff hr).mp hproj.symm
  have hdet := det_constant q u
  unfold det at hdet
  rw [hx, hv] at hdet
  constructor
  · apply mul_right_cancel₀ hr
    linear_combination x a * hdot - v a * hdet
  · apply mul_right_cancel₀ hr
    linear_combination v a * hdot + x a * hdet

/-- Action on any oriented complementary column of unit area. -/
theorem shear (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Solves h c y w a b) (hd : det x v y w a = 1)
    {s : ℝ} (hs : s ^ 2 = 1) (hx : x b = s * x a) (hv : v b = s * v a) :
    s * y b = y a + C h c x v a b * x a ∧ s * w b = w a + C h c x v a b * v a := by
  simpa only [hd, one_mul] using
    shear_arbitrary hc q u (radius_ne_zero q u (hd.trans_ne one_ne_zero) a left_mem_uIcc) hs hx hv

/-- On the section with zero velocity the signed second column reads off the shear. -/
theorem C_eq_entry (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x v a b) (u : Solves h c y w a b)
    (hxa : x a ≠ 0) (hva : v a = 0) (hy : y a = 0) (hw : w a = 1)
    {s : ℝ} (hs : s ^ 2 = 1) (hx : x b = s * x a) (hv : v b = s * v a) :
    C h c x v a b = s * y b / x a ^ 2 := by
  have hd : det x v y w a = x a := by simp [det, hva, hw]
  have hres := (shear_arbitrary hc q u
    (radius_ne_zero q u (hd.trans_ne hxa) a left_mem_uIcc) hs hx hv).1
  rw [hy, hd, zero_add] at hres
  rw [eq_div_iff (pow_ne_zero 2 hxa), hres]
  ring

/-! ## Physical velocities and primitive endpoints in the real Taylor method -/

/-- Conversion with the same placement of frequency factors as the physical derivative data. -/
theorem C_eq_second_order (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x (fun t => v t / h) a b)
    (u : Solves h c y (fun t => w t / h) a b)
    (hd : (x a * w a - v a * y a) / h ≠ 0) :
    C h c x (fun t => v t / h) a b =
      ((x b * y b + (v b / h) * w b / h) / (x b ^ 2 + (v b / h) ^ 2) -
       (x a * y a + (v a / h) * w a / h) / (x a ^ 2 + (v a / h) ^ 2)) /
          ((x a * w a - v a * y a) / h) := by
  have hd' : det x (fun t => v t / h) y (fun t => w t / h) a =
      (x a * w a - v a * y a) / h := by
    unfold det
    ring
  rw [C_eq_projection hc q u (hd'.trans_ne hd), hd']
  unfold parallelPart
  ring

/-- The primitive need only be tracked by its endpoint difference. -/
theorem D_eq_primitive (hc : ContinuousOn c (uIcc a b)) (q : Solves h c x v a b)
    {A : ℝ → ℝ} (hA : ∀ t ∈ uIcc a b, HasDerivAt A (c t * (x t * x t)) t) :
    D h c x v a b = 2 * h * (A b - A a) + (x b * v b - x a * v a) := by
  have hA' : ∀ t ∈ uIcc a b, HasDerivAt A (c t * x t ^ 2) t := by
    simpa only [sq] using hA
  rw [D_eq_direct hc q, intervalIntegral.integral_eq_sub_of_hasDerivAt hA'
    (hc.mul (q.continuous_x.pow 2)).intervalIntegrable]

theorem D_eq_second_order (hc : ContinuousOn c (uIcc a b))
    (q : Solves h c x (fun t => v t / h) a b) {A : ℝ → ℝ}
    (hA : ∀ t ∈ uIcc a b, HasDerivAt A (c t * (x t * x t)) t) (hz : A a = 0) :
    D h c x (fun t => v t / h) a b =
      2 * h * A b + (x b * v b - x a * v a) / h := by
  rw [D_eq_primitive hc q hA, hz]
  ring

/-! ## Additivity across consecutive section arcs, including sign changes -/

theorem C_signed_arc (h a b : ℝ) (c x v : ℝ → ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    C h (fun t => c (a + t)) (fun t => s * x (a + t)) (fun t => s * v (a + t))
      0 (b - a) = C h c x v a b := by
  unfold C
  calc
    _ = ∫ t in (0 : ℝ)..(b - a), cDensity h c x v (a + t) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [cDensity, mul_pow, hs, one_mul]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]

theorem D_signed_arc (h a b : ℝ) (c x v : ℝ → ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    D h (fun t => c (a + t)) (fun t => s * x (a + t)) (fun t => s * v (a + t))
      0 (b - a) = D h c x v a b := by
  unfold D
  calc
    _ = ∫ t in (0 : ℝ)..(b - a), dDensity h c x v (a + t) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [dDensity, mul_pow, hs, one_mul]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]

/-- No numerical factor depending on the number of hits enters the complete-word update. -/
theorem word_sums {τ : ℕ → ℝ} {n : ℕ}
    (hc : ∀ i < n, ContinuousOn c (uIcc (τ i) (τ (i + 1))))
    (q : ∀ i < n, Solves h c x v (τ i) (τ (i + 1)))
    (hr : ∀ i < n, ∀ t ∈ uIcc (τ i) (τ (i + 1)), x t ^ 2 + v t ^ 2 ≠ 0) :
    (∑ i ∈ Finset.range n, C h c x v (τ i) (τ (i + 1))) = C h c x v (τ 0) (τ n) ∧
    (∑ i ∈ Finset.range n, D h c x v (τ i) (τ (i + 1))) = D h c x v (τ 0) (τ n) :=
  ⟨intervalIntegral.sum_integral_adjacent_intervals (a := τ) (n := n)
    (fun i hi => (continuousOn_cDensity (hc i hi) (q i hi) (hr i hi)).intervalIntegrable),
   intervalIntegral.sum_integral_adjacent_intervals (a := τ) (n := n)
    (fun i hi => (continuousOn_dDensity (hc i hi) (q i hi)).intervalIntegrable)⟩

/-! ## Repetition of a signed periodic word -/

variable {T s : ℝ}

theorem cDensity_periodic (h : ℝ) (hc : Function.Periodic c T) (hs : s ^ 2 = 1)
    (hx : ∀ t, x (t + T) = s * x t) (hv : ∀ t, v (t + T) = s * v t) :
    Function.Periodic (cDensity h c x v) T := by
  intro t
  simp only [cDensity, hc t, hx t, hv t, mul_pow, hs, one_mul]

theorem dDensity_periodic (h : ℝ) (hc : Function.Periodic c T) (hs : s ^ 2 = 1)
    (hx : ∀ t, x (t + T) = s * x t) (hv : ∀ t, v (t + T) = s * v t) :
    Function.Periodic (dDensity h c x v) T := by
  intro t
  simp only [dDensity, hc t, hx t, hv t, mul_pow, hs, one_mul]

theorem C_repeat (n : ℕ) (hT : T ≠ 0)
    (hc : ContinuousOn c (uIcc a (a + T))) (q : Solves h c x v a (a + T))
    (hr : ∀ t ∈ uIcc a (a + T), x t ^ 2 + v t ^ 2 ≠ 0)
    (hp : Function.Periodic c T) (hs : s ^ 2 = 1)
    (hx : ∀ t, x (t + T) = s * x t) (hv : ∀ t, v (t + T) = s * v t) :
    C h c x v a (a + n * T) = n * C h c x v a (a + T) := by
  have hp' := cDensity_periodic h hp hs hx hv
  have hi := hp'.intervalIntegrable hT (continuousOn_cDensity hc q hr).intervalIntegrable
  simpa only [C, zsmul_eq_mul, Int.cast_natCast] using
    hp'.intervalIntegral_add_zsmul_eq (n : ℤ) a hi

theorem D_repeat (n : ℕ) (hT : T ≠ 0)
    (hc : ContinuousOn c (uIcc a (a + T))) (q : Solves h c x v a (a + T))
    (hp : Function.Periodic c T) (hs : s ^ 2 = 1)
    (hx : ∀ t, x (t + T) = s * x t) (hv : ∀ t, v (t + T) = s * v t) :
    D h c x v a (a + n * T) = n * D h c x v a (a + T) := by
  have hp' := dDensity_periodic h hp hs hx hv
  have hi := hp'.intervalIntegrable hT (continuousOn_dDensity hc q).intervalIntegrable
  simpa only [D, zsmul_eq_mul, Int.cast_natCast] using
    hp'.intervalIntegral_add_zsmul_eq (n : ℤ) a hi

/-- Passing to any positive number of signed periods preserves the parameter. -/
theorem K_repeat {n : ℕ} (hn : 0 < n) (hT : T ≠ 0)
    (hc : ContinuousOn c (uIcc a (a + T))) (q : Solves h c x v a (a + T))
    (hr : ∀ t ∈ uIcc a (a + T), x t ^ 2 + v t ^ 2 ≠ 0)
    (hp : Function.Periodic c T) (hs : s ^ 2 = 1)
    (hx : ∀ t, x (t + T) = s * x t) (hv : ∀ t, v (t + T) = s * v t) :
    K h c x v a (a + n * T) = K h c x v a (a + T) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold K
  rw [D_repeat n hT hc q hp hs hx hv, C_repeat n hT hc q hr hp hs hx hv,
    ← mul_neg, mul_div_mul_left _ _ hn']

/-- The parameter is independent of the marked starting point. -/
theorem K_independent_mark (h a b : ℝ) (hp : Function.Periodic c T) (hs : s ^ 2 = 1)
    (hx : ∀ t, x (t + T) = s * x t) (hv : ∀ t, v (t + T) = s * v t) :
    K h c x v a (a + T) = K h c x v b (b + T) := by
  unfold K C D
  rw [(cDensity_periodic h hp hs hx hv).intervalIntegral_add_eq a b,
    (dDensity_periodic h hp hs hx hv).intervalIntegral_add_eq a b]

theorem K_sq (hC : C h c x v a b < 0) (hD : 0 < D h c x v a b) :
    K h c x v a b ^ 2 = D h c x v a b / -C h c x v a b :=
  Real.sq_sqrt (div_pos hD (neg_pos.mpr hC)).le

theorem K_pos (hC : C h c x v a b < 0) (hD : 0 < D h c x v a b) :
    0 < K h c x v a b :=
  Real.sqrt_pos.mpr (div_pos hD (neg_pos.mpr hC))

theorem D_eq_mul_K_sq (hC : C h c x v a b < 0) (hD : 0 < D h c x v a b) :
    D h c x v a b = -C h c x v a b * K h c x v a b ^ 2 := by
  rw [K_sq hC hD, mul_div_cancel₀ _ (neg_pos.mpr hC).ne']

/-- Rational endpoint comparisons suffice. The lower test also forces positive action. -/
theorem K_between (hC : C h c x v a b < 0) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hlow : l ^ 2 * -C h c x v a b < D h c x v a b)
    (hhigh : D h c x v a b < r ^ 2 * -C h c x v a b) :
    l < K h c x v a b ∧ K h c x v a b < r := by
  have hc := neg_pos.mpr hC
  have hlow' := (lt_div_iff₀ hc).mpr hlow
  exact ⟨(Real.lt_sqrt hl).mpr hlow',
    (Real.sqrt_lt (le_trans (sq_nonneg _) hlow'.le) hr).mpr ((div_lt_iff₀ hc).mpr hhigh)⟩

end Kirchhoff.Passive
