module

public import Kirchhoff.PDE.Sine
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

/-!
# The real sine transform of the Dirichlet string

Odd reflection turns orthogonality to the positive sine frequencies into
orthogonality to all characters of the circle of length `2π`. The interval
Fourier theorem then gives completeness. Applying the resulting real
Hilbert basis avoids changes of measure in the physical Parseval identity.
-/

noncomputable section

namespace Kirchhoff

open MeasureTheory Set
open scoped Real RealInnerProductSpace

/-- Lebesgue measure restricted to the string. -/
abbrev stringMeasure : Measure ℝ := volume.restrict (Ioo 0 π)

namespace SineReflection

/-- Extend by zero and subtract the reflection. Values at the three endpoints
are zero, irrespective of the chosen representative of the original function. -/
def oddExtension (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.ofReal ((Ioo 0 π).indicator f x) - Complex.ofReal ((Ioo 0 π).indicator f (-x))

theorem oddExtension_eq {x : ℝ} (hx : x ∈ Ioo 0 π) (f : ℝ → ℝ) :
    oddExtension f x = (f x : ℂ) := by
  have hn : -x ∉ Ioo 0 π := fun h => (neg_lt_zero.mpr hx.1).not_ge h.1.le
  simp [oddExtension, indicator_of_mem hx, indicator_of_notMem hn]

theorem oddExtension_neg (f : ℝ → ℝ) (x : ℝ) :
    oddExtension f (-x) = -oddExtension f x := by
  simp [oddExtension]

variable {f : ℝ → ℝ}

private theorem reflect_preserving : MeasurePreserving (fun x : ℝ => -x) volume volume := by
  refine ⟨measurable_neg, ?_⟩
  simpa using Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)

theorem memLp_oddExtension (hf : MemLp f 2 stringMeasure) :
    MemLp (oddExtension f) 2 volume := by
  have hg : MemLp ((Ioo 0 π).indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hf
  have hg' : MemLp (fun x => Complex.ofReal ((Ioo 0 π).indicator f x)) 2 volume := hg.ofReal
  exact hg'.sub (hg'.comp_measurePreserving reflect_preserving)

private theorem integral_sin_eq_zero (h : ∀ n, coeff f n = 0) (k : ℤ) :
    (∫ x in Ioo 0 π, f x * Real.sin (k * x)) = 0 := by
  have hp (n : ℕ) : (∫ x in Ioo 0 π, f x * Real.sin (freq n * x)) = 0 := by
    have hz : Real.sqrt (2 / π) * (∫ x in Ioo 0 π, f x * Real.sin (freq n * x)) = 0 := by
      refine Eq.trans ?_ (h n)
      rw [← integral_const_mul, coeff]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by simp [sine, mul_left_comm]
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  cases k with
  | ofNat k =>
    cases k with
    | zero => simp
    | succ n => simpa [freq] using hp n
  | negSucc n =>
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, Real.sin_neg,
      mul_neg, integral_neg]
    simpa [freq] using congrArg Neg.neg (hp n)

/-- Integration against a character and the odd extension reduces to a real sine integral. -/
private def term (f : ℝ → ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) * oddExtension f x

private theorem reflected_sum {x : ℝ} (hx : x ∈ Ioo 0 π) (k : ℤ) :
    term f k (-x) + term f k x =
      (2 * Complex.I) * ((f x * Real.sin (k * x) : ℝ) : ℂ) := by
  simp only [term, mul_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, oddExtension_neg, oddExtension_eq hx, Complex.ofReal_mul,
    Complex.ofReal_sin]
  ring

private theorem integral_term (hf : MemLp f 2 stringMeasure) (h : ∀ n, coeff f n = 0)
    (k : ℤ) : (∫ x in -π..π, term f k x) = 0 := by
  have inte (g : ℝ → ℂ) (hg : MemLp g 2 volume) (a b : ℝ) :
      IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    exact (hg.restrict (Ioc (min a b) (max a b))).integrable (by norm_num)
  have it (a b : ℝ) : IntervalIntegrable (term f k) volume a b :=
    (inte _ (memLp_oddExtension hf) a b).continuousOn_mul
      (g := fun x => Complex.exp (((k * x : ℝ) : ℂ) * Complex.I)) (by fun_prop)
  have ir : IntervalIntegrable (fun x => term f k (-x)) volume 0 π := by
    have hg := (memLp_oddExtension hf).comp_measurePreserving
      reflect_preserving
    exact (inte _ hg 0 π).continuousOn_mul
      (g := fun x => Complex.exp (((k * -x : ℝ) : ℂ) * Complex.I)) (by fun_prop)
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := π) (term f k)
  rw [neg_zero] at hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (it (-π) 0) (it 0 π), ← hr,
    ← intervalIntegral.integral_add ir (it 0 π)]
  calc
    _ = ∫ x in (0 : ℝ)..π, (2 * Complex.I) * ((f x * Real.sin (k * x) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun _ hx => reflected_sum hx k
    _ = 0 := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
        integral_sin_eq_zero h k, Complex.ofReal_zero, mul_zero]

theorem period_pos : -π < π := neg_lt_self Real.pi_pos

theorem fourier_zero (hf : MemLp f 2 stringMeasure) (h : ∀ n, coeff f n = 0)
    (k : ℤ) : AddCircle.fourierCoeffOn period_pos (oddExtension f) k = 0 := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have he (x : ℝ) :
      AddCircle.fourier (-k) (x : AddCircle (π - -π)) • oddExtension f x = term f (-k) x := by
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, term]
    congr 2
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    rw [Complex.ofReal_sub, Complex.ofReal_neg, sub_neg_eq_add, ← two_mul,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    field_simp
  simp_rw [he, integral_term hf h, smul_zero]

end SineReflection

open SineReflection in
/-- Vanishing of every sine coefficient determines the zero vector in real L². -/
theorem coeff_complete {f : ℝ → ℝ} (hf : MemLp f 2 stringMeasure) (h : ∀ n, coeff f n = 0) :
    f =ᵐ[stringMeasure] 0 := by
  have hg := (memLp_oddExtension hf).restrict (Ioc (-π) π)
  have z := AddCircle.tsum_sq_fourierCoeffOn period_pos hg
  simp only [fourier_zero hf h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero, smul_eq_mul] at z
  have hp : -π < π := neg_lt_self Real.pi_pos
  rw [intervalIntegral.integral_of_le hp.le] at z
  have hz := (mul_eq_zero.mp z.symm).resolve_left (inv_ne_zero (sub_pos.mpr hp).ne')
  have hi : Integrable (fun x => ‖oddExtension f x‖ ^ 2)
      (volume.restrict (Ioc (-π) π)) := by
    apply MemLp.integrable_norm_pow _ (by decide : (2 : ℕ) ≠ 0)
    simpa using hg
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp hz
  have sub : Ioo 0 π ⊆ Ioc (-π) π := fun _ hx =>
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans hx.1, hx.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub he,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := π))] with x hx hmem
  have hzero : oddExtension f x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  rwa [oddExtension_eq hmem, Complex.ofReal_eq_zero] at hzero

/-- The normalized Dirichlet eigenfunction as a vector in the real Hilbert space. -/
def sineLp (n : ℕ) : Lp ℝ 2 stringMeasure := (memLp_sine n).toLp (sine n)

theorem sineLp_ae (n : ℕ) : sineLp n =ᵐ[stringMeasure] sine n := (memLp_sine n).coeFn_toLp

theorem orthonormal_sineLp : Orthonormal ℝ sineLp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def, ← integral_sine_mul_sine m n]
  apply integral_congr_ae
  filter_upwards [sineLp_ae m, sineLp_ae n] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem inner_sineLp (f : Lp ℝ 2 stringMeasure) (n : ℕ) :
    ⟪sineLp n, f⟫ = coeff f n := by
  rw [L2.inner_def, coeff]
  apply integral_congr_ae
  filter_upwards [sineLp_ae n] with x hx
  rw [Real.inner_apply, hx, mul_comm]

theorem sine_orthogonal_eq_bot :
    (Submodule.span ℝ (range sineLp))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply Lp.ext
  refine Filter.EventuallyEq.trans (coeff_complete (Lp.memLp f) ?_) (Lp.coeFn_zero ℝ _ _).symm
  intro n
  rw [← inner_sineLp]
  exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self n))

/-- Real Dirichlet sine basis on the open interval. -/
def sineBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 stringMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sineLp sine_orthogonal_eq_bot

@[simp] theorem coe_sineBasis : ⇑sineBasis = sineLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem sineBasis_repr (f : Lp ℝ 2 stringMeasure) (n : ℕ) :
    sineBasis.repr f n = coeff f n := by
  rw [HilbertBasis.repr_apply_apply, coe_sineBasis, inner_sineLp]

theorem sineBasis_repr_toLp {f : ℝ → ℝ} (hf : MemLp f 2 stringMeasure) (n : ℕ) :
    sineBasis.repr (hf.toLp f) n = coeff f n := by
  rw [sineBasis_repr, coeff, coeff]
  exact integral_congr_ae (hf.coeFn_toLp.mul (Filter.EventuallyEq.refl _ _))

/-- The sine series converges unconditionally in the real L² norm. -/
theorem hasSum_sineSeries {f : ℝ → ℝ} (hf : MemLp f 2 stringMeasure) :
    HasSum (fun n => coeff f n • sineLp n) (hf.toLp f) := by
  simpa only [sineBasis_repr_toLp hf, coe_sineBasis] using sineBasis.hasSum_repr (hf.toLp f)

/-- Parseval's identity in bilinear form for real representatives. -/
theorem hasSum_coeff_mul_coeff {f g : ℝ → ℝ} (hf : MemLp f 2 stringMeasure)
    (hg : MemLp g 2 stringMeasure) :
    HasSum (fun n => coeff f n * coeff g n) (∫ x in Ioo 0 π, f x * g x) := by
  have hi : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in Ioo 0 π, f x * g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy]
  rw [← hi]
  refine (sineBasis.hasSum_inner_mul_inner _ _).congr_fun fun n => ?_
  rw [real_inner_comm (sineBasis n) (hf.toLp f), ← HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply, sineBasis_repr_toLp hf, sineBasis_repr_toLp hg]

theorem hasSum_sq_coeff {f : ℝ → ℝ} (hf : MemLp f 2 stringMeasure) :
    HasSum (fun n => coeff f n ^ 2) (∫ x in Ioo 0 π, f x ^ 2) := by
  simpa only [sq] using hasSum_coeff_mul_coeff hf hf

theorem summable_sq_coeff {f : ℝ → ℝ} (hf : MemLp f 2 stringMeasure) :
    Summable (fun n => coeff f n ^ 2) :=
  (hasSum_sq_coeff hf).summable

theorem parseval {f : ℝ → ℝ} (hf : MemLp f 2 stringMeasure) :
    (∑' n, coeff f n ^ 2) = ∫ x in Ioo 0 π, f x ^ 2 :=
  (hasSum_sq_coeff hf).tsum_eq

/-- Every real square-summable sequence is the list of Fourier coefficients
of a real square-integrable displacement. -/
theorem exists_coeff {a : ℕ → ℝ} (ha : Summable (fun n => a n ^ 2)) :
    ∃ f : ℝ → ℝ, MemLp f 2 stringMeasure ∧ ∀ n, coeff f n = a n := by
  have hm : Memℓp a 2 := by
    rw [memℓp_gen_iff (by simp)]
    simpa [Real.norm_eq_abs] using ha
  let y : lp (fun _ : ℕ => ℝ) 2 := ⟨a, hm⟩
  let x := sineBasis.repr.symm y
  refine ⟨x, Lp.memLp x, fun n => ?_⟩
  rw [← sineBasis_repr, show sineBasis.repr x = y from sineBasis.repr.apply_symm_apply y]
  rfl

end Kirchhoff
