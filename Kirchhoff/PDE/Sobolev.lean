module

public import Kirchhoff.Gevrey.Specification
public import Kirchhoff.PDE.Reconstruction
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Ordinary Sobolev growth on the string

Use the derivative and Slobodeckij norms on the open interval. For an arbitrary
positive exponent, bounded sets in this norm are approximated in L² by finitely
many local averages. The proof compares these averages at a fixed resolution,
so it needs no uniform equivalence between spectral and ordinary Sobolev norms.
-/

noncomputable section

namespace Kirchhoff.Sobolev

open MeasureTheory Filter Real Set
open scoped Topology ENNReal ContDiff

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Squared fractional seminorm on the interval, with no reflection across the ends.
The integrand has value zero on the diagonal, a null set. -/
def gagliardoSq (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 π, ∫⁻ y in Ioo 0 π,
    ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * s))

end

/-- Squared ordinary Sobolev norm for smooth representatives. At integer orders,
only the L² norms of the derivatives enter. -/
def ordinarySq (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range (⌊s⌋₊ + 1),
    ∫⁻ x in Ioo 0 π, ENNReal.ofReal ((iteratedDeriv k f x) ^ 2)) +
  if s = ⌊s⌋₊ then 0 else gagliardoSq (s - ⌊s⌋₊) (iteratedDeriv ⌊s⌋₊ f)

variable {f g : ℝ → ℝ} {s M a b x y δ : ℝ}

theorem ordinarySq_one_add (hs : 0 ≤ s) (f : ℝ → ℝ) :
    ordinarySq (1 + s) f =
      (∫⁻ x in Ioo 0 π, ENNReal.ofReal (f x ^ 2)) + ordinarySq s (deriv f) := by
  rw [add_comm (1 : ℝ), ordinarySq, ordinarySq, Nat.floor_add_one hs,
    Finset.sum_range_succ', iteratedDeriv_zero]
  simp only [iteratedDeriv_succ', Nat.cast_add, Nat.cast_one, add_left_inj, add_sub_add_right_eq_sub]
  ac_rfl

private theorem ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} :
    IntegrableOn f (Ioo a b) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem const_int (hab : a ≤ b) (c : ℝ) :
    (∫ _x in Ioo a b, c) = (b - a) * c := by
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

private theorem square_int_le (hf : Continuous f) (hM : 0 ≤ M)
    (h : ordinarySq s f ≤ ENNReal.ofReal M) :
    (∫ x in Ioo 0 π, f x ^ 2) ≤ M := by
  rw [← ENNReal.ofReal_le_ofReal_iff hM,
    ofReal_integral_eq_lintegral_ofReal (ioo (f := fun x => f x ^ 2) (by fun_prop)) (.of_forall fun x => sq_nonneg _)]
  refine le_trans ?_ h
  rw [ordinarySq]
  apply le_add_right
  simpa only [iteratedDeriv_zero] using Finset.single_le_sum
    (f := fun k => ∫⁻ x in Ioo 0 π, ENNReal.ofReal (iteratedDeriv k f x ^ 2))
    (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.zero_lt_succ ⌊s⌋₊))

private theorem deriv_int_le (hf : Continuous (deriv f)) (hM : 0 ≤ M)
    (hs : 1 ≤ s) (h : ordinarySq s f ≤ ENNReal.ofReal M) :
    (∫ x in Ioo 0 π, deriv f x ^ 2) ≤ M := by
  apply square_int_le hf hM (s := s - 1)
  rw [← sub_add_cancel s 1, add_comm, ordinarySq_one_add (sub_nonneg.mpr hs)] at h
  exact le_of_add_le_right h

private theorem fractional_le (hs : 0 < s) (hs' : s < 1)
    (h : ordinarySq s f ≤ ENNReal.ofReal M) :
    gagliardoSq s f ≤ ENNReal.ofReal M := by
  simp only [ordinarySq, Nat.floor_eq_zero.mpr hs', Nat.cast_zero, hs.ne',
    ite_false, sub_zero, iteratedDeriv_zero] at h
  exact le_of_add_le_right h

/-- Cauchy–Schwarz for interval averages, by integrating a square. -/
private theorem integral_sq_bound (hf : Continuous f) (hab : a < b) :
    (∫ x in Ioo a b, f x) ^ 2 ≤ (b - a) * ∫ x in Ioo a b, f x ^ 2 := by
  let m := (∫ x in Ioo a b, f x) / (b - a)
  have hb : 0 < b - a := sub_pos.mpr hab
  have hm : m * (b - a) = ∫ x in Ioo a b, f x := div_mul_cancel₀ _ hb.ne'
  have hv : (0 : ℝ) ≤ ∫ x in Ioo a b, (f x ^ 2 - 2 * m * f x) + m ^ 2 :=
    integral_nonneg fun x => by change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (f x - m)]
  rw [integral_add (f := fun x => f x ^ 2 - 2 * m * f x) (g := fun _ => m ^ 2)
    (ioo (by fun_prop)) (ioo continuous_const),
    integral_sub (f := fun x => f x ^ 2) (g := fun x => 2 * m * f x)
      (ioo (by fun_prop)) (ioo (by fun_prop)),
    integral_const_mul, const_int hab.le, ← hm] at hv
  rw [← hm]
  nlinarith only [mul_nonneg hb.le hv]

/-- Regularization at twice the window radius makes the comparison density continuous. -/
private def kernel (s δ : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f x - f y) ^ 2 / (max (2 * δ) |x - y|) ^ (1 + 2 * s)

private def localDensity (s δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioo 0 π, kernel s δ f x y

private theorem kernel_nonneg (hδ : 0 < δ) (s : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    0 ≤ kernel s δ f x y := by
  unfold kernel
  positivity

private theorem kernel_continuous (hδ : 0 < δ) (hf : Continuous f) (s : ℝ) :
    Continuous (kernel s δ f).uncurry := by
  unfold kernel Function.uncurry
  have h : ∀ p : ℝ × ℝ, 0 < max (2 * δ) |p.1 - p.2| :=
    fun p => lt_of_lt_of_le (by positivity) (le_max_left _ _)
  exact ((hf.comp continuous_fst).sub (hf.comp continuous_snd) |>.pow 2).div
    ((continuous_const.max ((continuous_fst.sub continuous_snd).abs)).rpow_const
      (fun p => Or.inl (h p).ne')) (fun p => (Real.rpow_pos_of_pos (h p) _).ne')

private theorem density_nonneg (hδ : 0 < δ) (s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ localDensity s δ f x :=
  integral_nonneg (kernel_nonneg hδ s f x)

private theorem density_continuous (hδ : 0 < δ) (hf : Continuous f) (s : ℝ) :
    Continuous (localDensity s δ f) := by
  unfold localDensity
  simp_rw [← integral_Icc_eq_integral_Ioo]
  exact continuous_parametric_integral_of_continuous
    (kernel_continuous hδ hf s) isCompact_Icc

private theorem density_bound (hδ : 0 < δ) (hf : Continuous f) (hs : 0 < s) :
    ENNReal.ofReal (∫ x in Ioo 0 π, localDensity s δ f x) ≤ gagliardoSq s f := by
  rw [ofReal_integral_eq_lintegral_ofReal (ioo (density_continuous hδ hf s))
    (Filter.Eventually.of_forall (density_nonneg hδ s f))]
  apply lintegral_mono
  intro x
  have hc : Continuous (kernel s δ f x) := (kernel_continuous hδ hf s).uncurry_left x
  dsimp only
  rw [localDensity, ofReal_integral_eq_lintegral_ofReal (ioo hc)
    (Filter.Eventually.of_forall (kernel_nonneg hδ s f x))]
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  by_cases he : x = y
  · subst y; simp [kernel]
  unfold kernel
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr he)) _)
    (Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) (by positivity))

private theorem restricted_sq_le (hf : Continuous f) (ha : 0 ≤ a) (hb : b ≤ π) :
    (∫ x in Ioo a b, f x ^ 2) ≤ ∫ x in Ioo 0 π, f x ^ 2 :=
  setIntegral_mono_set (ioo (hf.pow 2)) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ h => Ioo_subset_Ioo ha hb h)

private theorem derivative_bound (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (hM : 0 ≤ M) (hs : 1 ≤ s) (h : ordinarySq s f ≤ ENNReal.ofReal M)
    (ha : 0 ≤ a) (hb : b ≤ π) (hab : a ≤ b) :
    (f b - f a) ^ 2 ≤ (b - a) * M := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hd x).hasDerivAt) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
  exact (integral_sq_bound hc hlt).trans <|
    mul_le_mul_of_nonneg_left ((restricted_sq_le hc ha hb).trans (deriv_int_le hc hM hs h))
      (sub_nonneg.mpr hlt.le)

private def mean (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ y in Ioo a b, f y) / (b - a)

private theorem mean_sq (hf : Continuous f) (hab : a < b) :
    mean a b f ^ 2 ≤ (∫ y in Ioo a b, f y ^ 2) / (b - a) := by
  have h := sub_pos.mpr hab
  rw [mean, div_pow, div_le_div_iff₀ (sq_pos_of_pos h) h]
  exact (mul_le_mul_of_nonneg_right (integral_sq_bound hf hab) h.le).trans_eq (by ring)

private theorem mean_bound (hf : Continuous f) (hM : 0 ≤ M)
    (h : ordinarySq s f ≤ ENNReal.ofReal M)
    (ha : 0 ≤ a) (hb : b ≤ π) (hδ : 0 < δ) (hab : δ ≤ b - a) :
    |mean a b f| ≤ √(M / δ) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (mean_sq hf (sub_pos.mp (hδ.trans_le hab))).trans
    (div_le_div₀ hM ((restricted_sq_le hf ha hb).trans (square_int_le hf hM h)) hδ hab)

private theorem mean_error (hf : Continuous f) (hab : a < b) (x : ℝ) :
    (f x - mean a b f) ^ 2 ≤ (∫ y in Ioo a b, (f x - f y) ^ 2) / (b - a) := by
  have hm : f x - mean a b f = mean a b (fun y => f x - f y) := by
    rw [mean, mean, integral_sub (ioo continuous_const) (ioo hf), const_int hab.le,
      sub_div, mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne']
  rw [hm]
  exact mean_sq (continuous_const.sub hf) hab

private theorem fractional_error (hδ : 0 < δ) (hf : Continuous f)
    (ha : 0 ≤ a) (hb : b ≤ π) (hw : δ ≤ b - a) (hw' : b - a ≤ 2 * δ)
    (hx : x ∈ Icc a b) (s : ℝ) :
    (f x - mean a b f) ^ 2 ≤ 2 * (2 * δ) ^ (2 * s) * localDensity s δ f x := by
  have hpos : 0 < b - a := hδ.trans_le hw
  have hc : Continuous (kernel s δ f x) := (kernel_continuous hδ hf s).uncurry_left x
  have hcut : (∫ y in Ioo a b, kernel s δ f x y) ≤ localDensity s δ f x :=
    setIntegral_mono_set (ioo hc) (.of_forall (kernel_nonneg hδ s f x))
      (.of_forall fun _ h => Ioo_subset_Ioo ha hb h)
  let r := (2 * δ) ^ (1 + 2 * s)
  have hr : 0 < r := by unfold r; positivity
  have hdist (y : ℝ) (hy : y ∈ Ioo a b) : |x - y| ≤ 2 * δ := by
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have he : (∫ y in Ioo a b, (f x - f y) ^ 2) =
      r * (∫ y in Ioo a b, kernel s δ f x y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
    rw [kernel, max_eq_left (hdist y hy)]
    exact (mul_div_cancel₀ _ hr.ne').symm
  refine (mean_error hf (sub_pos.mp hpos) x).trans ?_
  rw [he, div_le_iff₀ hpos]
  refine (mul_le_mul_of_nonneg_left hcut hr.le).trans ?_
  have hr' : r = 2 * (2 * δ) ^ (2 * s) * δ := by
    unfold r
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    ring
  rw [hr', mul_right_comm _ δ]
  exact mul_le_mul_of_nonneg_left hw
    (mul_nonneg (by positivity) (density_nonneg hδ s f x))

private theorem integer_error (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    (hM : 0 ≤ M) (hs : 1 ≤ s) (h : ordinarySq s f ≤ ENNReal.ofReal M)
    (ha : 0 ≤ a) (hb : b ≤ π) (hab : a < b) (hw : b - a ≤ 2 * δ)
    (hx : x ∈ Icc a b) :
    (f x - mean a b f) ^ 2 ≤ 2 * δ * M := by
  have hf := hd.continuous
  refine (mean_error hf hab x).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hab), mul_comm (2 * δ * M), ← const_int hab.le]
  refine setIntegral_mono_on (ioo (by fun_prop)) (ioo continuous_const) measurableSet_Ioo ?_
  intro y hy
  rcases le_total x y with hxy | hyx
  · rw [sub_sq_comm]
    exact (derivative_bound hd hc hM hs h (ha.trans hx.1) (hy.2.le.trans hb) hxy).trans
      (mul_le_mul_of_nonneg_right (by linarith [hx.1, hy.2]) hM)
  · exact (derivative_bound hd hc hM hs h (ha.trans hy.1.le) (hx.2.trans hb) hyx).trans
      (mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.1]) hM)

private structure Controlled (s M : ℝ) (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  cont : Continuous (deriv f)
  bound : ordinarySq s f ≤ ENNReal.ofReal M

private def errorBound (s M δ : ℝ) : ℝ :=
  (2 * (2 * δ) ^ (2 * s) + 2 * δ * π) * M

/-- A single continuous majorant handles all windows at the chosen resolution. -/
private theorem Controlled.error (hf : Controlled s M f) (hs : 0 < s)
    (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ q : ℝ → ℝ, Continuous q ∧
      (∫ x in Ioo 0 π, q x) ≤ errorBound s M δ ∧
      ∀ a b, 0 ≤ a → b ≤ π → δ ≤ b - a → b - a ≤ 2 * δ →
        ∀ x ∈ Icc a b, (f x - mean a b f) ^ 2 ≤ q x := by
  rcases lt_or_ge s 1 with hlt | hge
  · refine ⟨fun x => 2 * (2 * δ) ^ (2 * s) * localDensity s δ f x,
      continuous_const.mul (density_continuous hδ hf.diff.continuous s), ?_,
      fun _ _ ha hb hw hw' _ hx =>
        fractional_error hδ hf.diff.continuous ha hb hw hw' hx s⟩
    have h := (ENNReal.ofReal_le_ofReal_iff hM).mp
      ((density_bound hδ hf.diff.continuous hs).trans (fractional_le hs hlt hf.bound))
    rw [integral_const_mul, errorBound]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM)
  · refine ⟨fun _ => 2 * δ * M, continuous_const, ?_,
      fun _ _ ha hb hw hw' _ hx => integer_error hf.diff hf.cont hM hge hf.bound
        ha hb (sub_pos.mp (hδ.trans_le hw)) hw' hx⟩
    rw [const_int pi_pos.le, errorBound]
    have hp : 0 ≤ 2 * (2 * δ) ^ (2 * s) * M := by positivity
    linarith

private def avg (δ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  mean (max 0 (y - δ)) (min π (y + δ)) f

private theorem width (hy : y ∈ Icc 0 π) (hδ₀ : 0 < δ) (hδ : δ ≤ π) :
    δ ≤ min π (y + δ) - max 0 (y - δ) ∧
      min π (y + δ) - max 0 (y - δ) ≤ 2 * δ := by
  rcases hy with ⟨h₁, h₂⟩
  rw [min_def, max_def]
  split <;> split <;> constructor <;> linarith

private theorem Controlled.avg_le (hf : Controlled s M f) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ π) (hy : y ∈ Icc 0 π) :
    |avg δ f y| ≤ √(M / δ) :=
  mean_bound hf.diff.continuous hM hf.bound (le_max_left _ _) (min_le_left _ _)
    hδ (width hy hδ hδ').1

private def budget (s M δ : ℝ) := 3 * (2 * errorBound s M δ + π * δ ^ 2)

private theorem small_budget (hs : 0 < s) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ π ∧ budget s M δ < ε := by
  have hc : Continuous (budget s M) := by
    unfold budget errorBound
    have h : 0 ≤ 2 * s := by positivity
    fun_prop (disch := positivity)
  have h0 : budget s M 0 = 0 := by
    simp [budget, errorBound, Real.zero_rpow (by positivity : 2 * s ≠ 0)]
  have hlim : Tendsto (budget s M) (𝓝[>] 0) (𝓝 (budget s M 0)) := hc.continuousWithinAt
  rw [h0] at hlim
  exact ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds |>.mono
      (fun _ h => h.le) |>.and (hlim.eventually_lt_const hε)))).exists

private theorem three_sq {u v a b r p q : ℝ} (hu : (u-a)^2 ≤ p)
    (hv : (v-b)^2 ≤ q) (hab : |a-b| ≤ r) :
    (u-v)^2 ≤ 3 * (p + q + r^2) := by
  have h : (a-b)^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hab 2
  nlinarith only [hu, hv, h, sq_nonneg ((u-a) - (a-b)), sq_nonneg ((u-a) - (b-v)),
    sq_nonneg ((a-b) - (b-v))]

/-- Nearby averages on a finite cover control the full squared distance. -/
private theorem close (hs : 0 < s) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ' : δ ≤ π)
    (hf : Controlled s M f) (hg : Controlled s M g)
    {S : Set ℝ} (hsu : S ⊆ Icc 0 π)
    (hcover : Icc 0 π ⊆ ⋃ y ∈ S, Metric.ball y δ)
    (havg : ∀ y ∈ S, |avg δ f y - avg δ g y| ≤ δ) :
    (∫ x in Ioo 0 π, (f x - g x)^2) ≤ budget s M δ := by
  obtain ⟨p, hp, hp', hp''⟩ := hf.error hs hM hδ
  obtain ⟨q, hq, hq', hq''⟩ := hg.error hs hM hδ
  have hfc := hf.diff.continuous
  have hgc := hg.diff.continuous
  calc
    _ ≤ ∫ x in Ioo 0 π, 3 * (p x + q x + δ^2) := by
      refine setIntegral_mono_on (ioo (by fun_prop)) (ioo (by fun_prop)) measurableSet_Ioo ?_
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (Ioo_subset_Icc_self hx))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxy
      have hx' : x ∈ Icc (max 0 (y-δ)) (min π (y+δ)) :=
        ⟨max_le hx.1.le (by linarith [hxy.1]), le_min hx.2.le (by linarith [hxy.2])⟩
      obtain ⟨hw, hw'⟩ := width (hsu hy) hδ hδ'
      exact three_sq (hp'' _ _ (le_max_left _ _) (min_le_left _ _) hw hw' x hx')
        (hq'' _ _ (le_max_left _ _) (min_le_left _ _) hw hw' x hx') (havg y hy)
    _ ≤ budget s M δ := by
      rw [integral_const_mul, integral_add (f := fun x => p x + q x) (ioo (by fun_prop))
        (ioo continuous_const), integral_add (ioo hp) (ioo hq), const_int pi_pos.le, budget]
      linarith

/-- L² precompactness of an ordinary Sobolev ball at any fixed positive order.
Both components are approximated by members of the given family. -/
theorem finite_approximation {ι : Type*} {F G : ι → ℝ → ℝ} {A : Set ι}
    (hs : 0 < s) (hM : 0 ≤ M)
    (hF : ∀ i ∈ A, Differentiable ℝ (F i) ∧ Continuous (deriv (F i)) ∧
      ordinarySq s (F i) ≤ ENNReal.ofReal M)
    (hG : ∀ i ∈ A, Differentiable ℝ (G i) ∧ Continuous (deriv (G i)) ∧
      ordinarySq s (G i) ≤ ENNReal.ofReal M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B ⊆ A, B.Finite ∧ ∀ i ∈ A, ∃ j ∈ B,
      (∫ x in Ioo 0 π, (F i x - F j x)^2) < ε ∧
      (∫ x in Ioo 0 π, (G i x - G j x)^2) < ε := by
  classical
  have hf (i) (hi : i ∈ A) : Controlled s M (F i) :=
    ⟨(hF i hi).1, (hF i hi).2.1, (hF i hi).2.2⟩
  have hg (i) (hi : i ∈ A) : Controlled s M (G i) :=
    ⟨(hG i hi).1, (hG i hi).2.1, (hG i hi).2.2⟩
  obtain ⟨δ, hδ, hδ', hbudget⟩ := small_budget hs M hε
  obtain ⟨S, hS, hfin, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).finite_cover_balls hδ
  let : Fintype S := hfin.fintype
  let data : ι → S → ℝ × ℝ := fun i y => (avg δ (F i) y, avg δ (G i) y)
  have hb : data '' A ⊆ Metric.closedBall 0 (√(M / δ)) := by
    rintro _ ⟨i, hi, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro y
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le ((hf i hi).avg_le hM hδ hδ' (hS y.property))
      ((hg i hi).avg_le hM hδ hδ' (hS y.property))
  have ht := (isCompact_closedBall _ _).totallyBounded.subset hb
  obtain ⟨T, hT, hTfin, hTcover⟩ := Metric.finite_approx_of_totallyBounded ht δ hδ
  obtain ⟨B, hB, hBfin, hBT⟩ := hTfin.exists_subset_finite_image_eq hT
  refine ⟨B, hB, hBfin, ?_⟩
  intro i hi
  obtain ⟨z, hz, hiz⟩ := mem_iUnion₂.mp (hTcover (mem_image_of_mem data hi))
  rw [← hBT] at hz
  obtain ⟨j, hj, rfl⟩ := hz
  have hclose (y : ℝ) (hy : y ∈ S) :
      |avg δ (F i) y - avg δ (F j) y| ≤ δ ∧ |avg δ (G i) y - avg δ (G j) y| ≤ δ := by
    have h := (dist_le_pi_dist (data i) (data j) ⟨y, hy⟩).trans (Metric.mem_ball.mp hiz).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
    exact h
  exact ⟨j, hj,
    (close hs hM hδ hδ' (hf i hi) (hf j (hB hj)) hS hcover (fun y hy => (hclose y hy).1)).trans_lt
      hbudget,
    (close hs hM hδ hδ' (hg i hi) (hg j (hB hj)) hS hcover (fun y hy => (hclose y hy).2)).trans_lt
      hbudget⟩

private theorem cosine_regular {a : ℕ → ℝ} (ha : Summable a)
    (hfa : Summable (fun n => freq n * a n)) :
    Differentiable ℝ (cosineSeries a) ∧ Continuous (deriv (cosineSeries a)) := by
  refine ⟨fun x => (hasDerivAt_cosineSeries ha hfa x).differentiableAt, ?_⟩
  rw [show deriv (cosineSeries a) = fun x => -sineSeries (fun n => freq n * a n) x from
    funext (fun x => (hasDerivAt_cosineSeries ha hfa x).deriv)]
  exact (continuous_sineSeries hfa).neg

private theorem sine_regular {a : ℕ → ℝ}
    (hfa : Summable (fun n => freq n * a n)) :
    Differentiable ℝ (sineSeries a) ∧ Continuous (deriv (sineSeries a)) := by
  have he : sineSeries a = displacement (fun n => freq n * a n) := by
    unfold displacement
    congr 1
    funext n
    exact (mul_div_cancel_left₀ _ (freq_ne_zero n)).symm
  rw [he, deriv_displacement hfa]
  exact ⟨fun x => (hasDerivAt_displacement hfa x).differentiableAt, continuous_cosineSeries hfa⟩

private theorem sine_distance {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    HasSum (fun n => (a n - b n)^2)
      (∫ x in Ioo 0 π, (sineSeries a x - sineSeries b x)^2) := by
  have he (x : ℝ) : sineSeries a x - sineSeries b x = sineSeries (fun n => a n - b n) x := by
    unfold sineSeries
    rw [← (summable_sineSeries ha x).tsum_sub (summable_sineSeries hb x)]
    exact tsum_congr fun n => (sub_mul _ _ _).symm
  simp_rw [he]
  exact hasSum_sineSeries_sq (ha.sub hb)

private theorem cosine_distance {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    HasSum (fun n => (a n - b n)^2)
      (∫ x in Ioo 0 π, (cosineSeries a x - cosineSeries b x)^2) := by
  have he (x : ℝ) : cosineSeries a x - cosineSeries b x =
      cosineSeries (fun n => a n - b n) x := by
    unfold cosineSeries
    rw [← (summable_cosineSeries ha x).tsum_sub (summable_cosineSeries hb x)]
    exact tsum_congr fun n => (sub_mul _ _ _).symm
  simp_rw [he]
  have h := hasSum_strain_displacement (ha.sub hb)
  rw [strain, deriv_displacement (ha.sub hb)] at h
  exact h

variable {ι : Type*} {l : Filter ι} {X V : ι → ℕ → ℝ} {c : ℝ}

/-- Escape of a finite amount of energy forces growth in the ordinary
Sobolev norm for every positive real exponent. This argument does not
impose any bound on the number of moving active frequencies. -/
theorem ordinary_tendsto (h : Escape.Escapes l X V c) (hc : 0 < c)
    (hreg : ∀ᶠ t in l, Summable (X t) ∧ Summable (V t) ∧
      Summable (fun n => freq n * X t n) ∧ Summable (fun n => freq n * V t n))
    (hs : 0 < s) :
    Tendsto (fun t => ordinarySq (1 + s) (displacement (X t)) +
      ordinarySq s (sineSeries (V t))) l (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro N
  let M : ℝ := N
  have hM : 0 ≤ M := Nat.cast_nonneg N
  let A := {t | (Summable (X t) ∧ Summable (V t) ∧
      Summable (fun n => freq n * X t n) ∧ Summable (fun n => freq n * V t n)) ∧
    ordinarySq (1 + s) (displacement (X t)) + ordinarySq s (sineSeries (V t)) ≤ ENNReal.ofReal M}
  obtain ⟨B, hB, hBfin, hcov⟩ := finite_approximation
    (F := fun t => cosineSeries (X t)) (G := fun t => sineSeries (V t))
    (A := A) hs hM (fun t ht => by
      obtain ⟨hd, hcd⟩ := cosine_regular ht.1.1 ht.1.2.2.1
      refine ⟨hd, hcd, ?_⟩
      have hb := ht.2
      rw [ordinarySq_one_add hs.le, deriv_displacement ht.1.1] at hb
      exact le_of_add_le_right (le_of_add_le_left hb))
    (fun t ht => by
      obtain ⟨hd, hcd⟩ := sine_regular ht.1.2.2.2
      exact ⟨hd, hcd, le_of_add_le_right ht.2⟩)
    (show 0 < c / 8 by positivity)
  have separated : ∀ᶠ t in l, ∀ j ∈ B, c / 4 ≤
      ∑' n, ((X t n - X j n)^2 + (V t n - V j n)^2) := by
    refine (eventually_all_finite hBfin).mpr ?_
    intro j hj
    have hj' := (hB hj).1
    apply h.separated hc
    · exact (hasSum_strain_displacement hj'.1).summable.add
        (hasSum_sineSeries_sq hj'.2.1).summable
    · filter_upwards [hreg] with t ht
      exact ((cosine_distance ht.1 hj'.1).add (sine_distance ht.2.1 hj'.2.1)).summable
  filter_upwards [hreg, separated] with t ht hsep
  by_contra h'
  have hA : t ∈ A := ⟨ht, by simpa [M] using le_of_not_gt h'⟩
  obtain ⟨j, hj, hjx, hjv⟩ := hcov t hA
  have hj' := (hB hj).1
  have hd := hsep j hj
  rw [((cosine_distance ht.1 hj'.1).add (sine_distance ht.2.1 hj'.2.1)).tsum_eq] at hd
  linarith only [hd, hjx, hjv]

private theorem abs_rpow_int {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun z : ℝ => |z| ^ r) (Ioo (-π) π) := by
  have hp : IntervalIntegrable (fun z : ℝ => |z| ^ r) volume 0 π := by
    have h := intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := π)
    rw [intervalIntegrable_iff, uIoc_of_le pi_pos.le] at h ⊢
    exact h.congr_fun (fun z hz => by rw [abs_of_pos hz.1]) measurableSet_Ioc
  have hm : IntervalIntegrable (fun z : ℝ => |z| ^ r) volume (-π) 0 := by
    simpa only [neg_zero, abs_neg] using ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hp).symm
  have hh := hm.trans hp
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [pi_pos])] at hh
  exact hh

private theorem kernel_majorant {L x y : ℝ}
    (h : ‖f x - f y‖ ≤ L * ‖x - y‖) (s : ℝ) :
    (f x - f y) ^ 2 / |x - y| ^ (1 + 2 * s) ≤ L ^ 2 * |x - y| ^ (1 - 2 * s) := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  have hp : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hp _), mul_assoc, ← Real.rpow_add hp,
    show 1 - 2 * s + (1 + 2 * s) = 2 by ring, Real.rpow_two, ← mul_pow]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)

/-- A bounded first derivative controls the singular integral by the
integrable kernel with exponent 1 − 2s. -/
theorem gagliardoSq_ne_top (hf : Differentiable ℝ f) (hdf : Continuous (deriv f))
    (hs : s < 1) : gagliardoSq s f ≠ ⊤ := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
    hdf.continuousOn
  let K : ℝ → ℝ := fun z => L ^ 2 * |z| ^ (1 - 2 * s)
  let H : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (K z)
  have hK : IntegrableOn K (Ioo (-π) π) :=
    (abs_rpow_int (r := 1 - 2 * s) (by linarith)).const_mul _
  have hKn : ∀ z, 0 ≤ K z := fun z => by unfold K; positivity
  have hfin : (∫⁻ z in Ioo (-π) π, H z) ≠ ⊤ := by
    unfold H
    rw [← ofReal_integral_eq_lintegral_ofReal hK (Filter.Eventually.of_forall hKn)]
    exact ENNReal.ofReal_ne_top
  let C := ∫⁻ z in Ioo (-π) π, H z
  have hC : (∫⁻ _x in Ioo 0 π, C) ≠ ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hC ?_
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  unfold C
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_right_eq_self ((Ioo (-π) π).indicator H) x]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y ∈ Ioo 0 π
  · have hxy : y - x ∈ Ioo (-π) π :=
      ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩
    rw [indicator_of_mem hy, indicator_of_mem hxy]
    unfold H K
    rw [abs_sub_comm y x]
    exact ENNReal.ofReal_le_ofReal (kernel_majorant
      ((convex_Icc (0 : ℝ) π).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hf z) hL (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx)) s)
  · rw [indicator_of_notMem hy]
    exact bot_le

/-- Smooth representatives have finite ordinary Sobolev norm at every order. -/
theorem ordinarySq_ne_top (hf : ContDiff ℝ ∞ f) (s : ℝ) : ordinarySq s f ≠ ⊤ := by
  rw [ordinarySq, ENNReal.add_ne_top]
  constructor
  · apply ENNReal.sum_ne_top.mpr
    intro k _
    have h : Continuous fun x => (iteratedDeriv k f x)^2 :=
      (hf.continuous_iteratedDeriv k (by simp)).pow 2
    rw [← ofReal_integral_eq_lintegral_ofReal
      (h.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  · split
    · exact ENNReal.zero_ne_top
    · apply gagliardoSq_ne_top (hf.differentiable_iteratedDeriv _ (by simp))
      · rw [← iteratedDeriv_succ]
        exact hf.continuous_iteratedDeriv _ (by simp)
      · linarith [Nat.lt_floor_add_one s]

/-- Ordinary product norm, used when both squared norms are finite. -/
def pairNorm (s : ℝ) (f g : ℝ → ℝ) : ℝ :=
  √((ordinarySq (1 + s) f + ordinarySq s g).toReal)

theorem pairNorm_sq {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    pairNorm s f g ^ 2 =
      (ordinarySq (1 + s) f).toReal + (ordinarySq s g).toReal := by
  rw [pairNorm, Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.toReal_add (ordinarySq_ne_top hf _) (ordinarySq_ne_top hg _)]

end Kirchhoff.Sobolev

namespace Kirchhoff

open MeasureTheory Filter Real Set
open scoped Topology ENNReal ContDiff

variable {X V : ℝ → ℕ → ℝ} {T t b c s : ℝ}

private theorem RapidOn.regular_pair (h : RapidOn T X) (ht : t ∈ Ico 0 T)
    (k : ℕ) :
    ContDiff ℝ (k : ℕ∞ω) (sineSeries (X t)) ∧
    ContDiff ℝ (k : ℕ∞ω) (cosineSeries (X t)) := by
  have ha := h.summable ht
  have hfa := h.mul_freq.summable ht
  induction k generalizing X with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, contDiff_zero]
    exact ⟨continuous_sineSeries ha, continuous_cosineSeries ha⟩
  | succ k ih =>
    obtain ⟨hs, hc⟩ := ih h.mul_freq hfa (h.mul_freq.mul_freq.summable ht)
    have he : sineSeries (X t) = displacement (fun n => freq n * X t n) := by
      unfold displacement
      congr 1
      funext n
      exact (mul_div_cancel_left₀ _ (freq_ne_zero n)).symm
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv]
    constructor
    · rw [he, deriv_displacement hfa]
      exact ⟨fun x => (hasDerivAt_displacement hfa x).differentiableAt, by simp, hc⟩
    · have hd := hasDerivAt_cosineSeries ha hfa
      rw [show deriv (cosineSeries (X t)) = -sineSeries (fun n => freq n * X t n) from
        funext fun x => (hd x).deriv]
      exact ⟨fun x => (hd x).differentiableAt, by simp, hs.neg⟩

theorem RapidOn.smooth_sineSeries (h : RapidOn T X) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (sineSeries (X t)) :=
  contDiff_infty.mpr fun k => (h.regular_pair ht k).1

theorem RapidOn.smooth_displacement (h : RapidOn T X) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (displacement (X t)) :=
  h.div_freq.smooth_sineSeries ht

theorem ModalSolution.ordinary_finite (h : ModalSolution b T X V) (ht : t ∈ Ico 0 T)
    (s : ℝ) :
    Sobolev.ordinarySq (1 + s) (reconstruct X t) +
      Sobolev.ordinarySq s (velocity (reconstruct X) t) ≠ ⊤ := by
  rw [h.velocity_eq ht, ENNReal.add_ne_top]
  exact ⟨Sobolev.ordinarySq_ne_top (h.rapidX.smooth_displacement ht) _,
    Sobolev.ordinarySq_ne_top (h.rapidV.smooth_sineSeries ht) _⟩

/-- Every positive ordinary Sobolev increment diverges along the full left
filter. The norm here is real and finite at every earlier time. -/
theorem ModalSolution.ordinary_norm_tendsto (h : ModalSolution b T X V)
    (hT : 0 < T) (hc : 0 < c) (he : Escape.Escapes (𝓝[<] T) X V c) (hs : 0 < s) :
    Tendsto (fun t => Sobolev.pairNorm s (reconstruct X t) (velocity (reconstruct X) t))
      (𝓝[<] T) atTop := by
  have hreg : ∀ᶠ t in 𝓝[<] T, Summable (X t) ∧ Summable (V t) ∧
      Summable (fun n => freq n * X t n) ∧ Summable (fun n => freq n * V t n) := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact ⟨h.rapidX.summable ht, h.rapidV.summable ht,
      h.rapidX.mul_freq.summable ht, h.rapidV.mul_freq.summable ht⟩
  have hlim : Tendsto (fun t => (Sobolev.ordinarySq (1 + s) (reconstruct X t) +
      Sobolev.ordinarySq s (velocity (reconstruct X) t)).toReal) (𝓝[<] T) atTop := by
    rw [← ENNReal.tendsto_ofReal_nhds_top]
    refine (Sobolev.ordinary_tendsto he hc hreg hs).congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    rw [ENNReal.ofReal_toReal (h.ordinary_finite ht s), h.velocity_eq ht]
    rfl
  exact Real.tendsto_sqrt_atTop.comp hlim

end Kirchhoff
