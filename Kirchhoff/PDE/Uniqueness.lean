module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Kirchhoff.PDE.Strip
public import Kirchhoff.PDE.SpaceIntegral
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Uniqueness up to the terminal time

For two classical solutions write `V = u_t − w_t`, `P = u_x − w_x` and
`c_u = 1 + ∫ u_x²`. The comparison energy is `D = ∫ V² + c_u ∫ P²`.
Spatial integration by parts cancels the principal terms in its derivative.
All bounds on the remaining terms are taken on a compact interval before
the terminal time. No uniform bound at the singular time is used.
-/

noncomputable section
namespace Kirchhoff

open Set Filter MeasureTheory Real
open scoped Topology ContDiff

namespace Comparison

/-- The real spatial pairing. -/
def pair (f g : ℝ → ℝ) : ℝ := ∫ x in Ioo 0 π, f x * g x

section Pair

variable {f g h : ℝ → ℝ}

private theorem integrable_mul (hf : ContinuousOn f (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π)) :
    Integrable (fun x => f x * g x) (volume.restrict (Ioo 0 π)) :=
  (hf.fun_mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem pair_comm (f g : ℝ → ℝ) : pair f g = pair g f := by
  unfold pair
  simp_rw [mul_comm]

theorem pair_nonneg (f : ℝ → ℝ) : 0 ≤ pair f f :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem pair_self_eq_zero_iff (hf : ContinuousOn f (Icc 0 π)) :
    pair f f = 0 ↔ EqOn f 0 (Icc 0 π) := by
  constructor
  · intro h
    have he : (fun x => f x * f x) =ᵐ[volume.restrict (Ioo 0 π)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (integrable_mul hf hf)).mp h
    have he' : f =ᵐ[volume.restrict (Icc 0 π)] 0 := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
      filter_upwards [he] with x hx
      exact mul_self_eq_zero.mp hx
    apply Measure.eqOn_of_ae_eq he' hf continuousOn_const
    rw [interior_Icc, closure_Ioo pi_pos.ne]
  · intro he
    unfold pair
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp [he (Ioo_subset_Icc_self hx)]

private theorem sq_linear_combination (hf : ContinuousOn f (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π)) (a b : ℝ) :
    0 ≤ a ^ 2 * pair f f - 2 * a * b * pair f g + b ^ 2 * pair g g := by
  have hff := (integrable_mul hf hf).const_mul (a ^ 2)
  have hfg := (integrable_mul hf hg).const_mul (2 * a * b)
  have hgg := (integrable_mul hg hg).const_mul (b ^ 2)
  unfold pair
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hff hfg, ← integral_add (hff.sub' hfg) hgg]
  apply integral_nonneg
  intro x
  change 0 ≤ a ^ 2 * (f x * f x) - 2 * a * b * (f x * g x) + b ^ 2 * (g x * g x)
  nlinarith [sq_nonneg (a * f x - b * g x)]

theorem pair_sq_le (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    pair f g ^ 2 ≤ pair f f * pair g g := by
  rcases (pair_nonneg f).eq_or_lt with h|h
  · have he := (pair_self_eq_zero_iff hf).mp h.symm
    have hz : pair f g = 0 := by
      unfold pair
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ))]
      · simp
      · intro x hx
        simp [he (Ioo_subset_Icc_self hx)]
    simp [hz, ← h]
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [sq_linear_combination hf hg (pair f g) (pair f f)]

theorem pair_diff (hf : ContinuousOn f (Icc 0 π)) (hg : ContinuousOn g (Icc 0 π)) :
    pair f f - pair g g = pair (f - g) (f + g) := by
  unfold pair
  rw [← integral_sub (integrable_mul hf hf) (integrable_mul hg hg)]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro x _
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

private theorem pair_linear {k : ℝ → ℝ} (a b : ℝ) (hf : ContinuousOn f (Icc 0 π))
    (hg : ContinuousOn g (Icc 0 π)) (hh : ContinuousOn h (Icc 0 π))
    (he : ∀ x ∈ Ioo 0 π, k x = a * g x + b * h x) :
    pair f k = a * pair f g + b * pair f h := by
  unfold pair
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_mul hf hg).const_mul _) ((integrable_mul hf hh).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [he x hx]
  ring

private theorem pair_parts {f' g' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 π, HasDerivWithinAt f (f' x) (Icc 0 π) x)
    (hg : ∀ x ∈ Icc 0 π, HasDerivWithinAt g (g' x) (Icc 0 π) x)
    (hf' : ContinuousOn f' (Icc 0 π)) (hg' : ContinuousOn g' (Icc 0 π))
    (hf₀ : f 0 = 0) (hfπ : f π = 0) :
    pair f g' = -pair g f' := by
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := f) (v := g)
    (by simpa only [uIcc_of_le pi_pos.le] using hf)
    (by simpa only [uIcc_of_le pi_pos.le] using hg)
    (hf'.intervalIntegrable_of_Icc pi_pos.le)
    (hg'.intervalIntegrable_of_Icc pi_pos.le)
  rw [pair_comm g f']
  unfold pair
  simpa only [hfπ, hf₀, zero_mul, sub_zero, zero_sub,
    intervalIntegral.integral_of_le pi_pos.le,
    setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    using hi

/-- The force due to the scalar coefficient difference costs only one
spatial derivative of the difference. -/
theorem force_bound {p v h q : ℝ → ℝ} {c c' : ℝ}
    (hp : ContinuousOn p (Icc 0 π)) (hv : ContinuousOn v (Icc 0 π))
    (hh : ContinuousOn h (Icc 0 π)) (hq : ContinuousOn q (Icc 0 π)) (hc : 1 ≤ c) :
    |2 * pair p h * pair v q + c' * pair p p| ≤
      (pair h h + pair q q + |c'|) * (pair v v + c * pair p p) := by
  have hn := pair_nonneg p
  have hm := pair_nonneg v
  have he₁ : pair p p ≤ pair v v + c * pair p p := by
    nlinarith [mul_le_mul_of_nonneg_right hc hn]
  have he₂ : pair v v ≤ pair v v + c * pair p p :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hc) hn)
  have hab : |2 * pair p h * pair v q| ≤ pair p h ^ 2 + pair v q ^ 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (pair p h + pair v q)]
    · nlinarith only [sq_nonneg (pair p h - pair v q)]
  calc
    _ ≤ |2 * pair p h * pair v q| + |c' * pair p p| := abs_add_le _ _
    _ ≤ (pair p p * pair h h + pair v v * pair q q) + |c'| * pair p p := by
      rw [abs_mul c', abs_of_nonneg hn]
      exact add_le_add (hab.trans (add_le_add (pair_sq_le hp hh) (pair_sq_le hv hq))) le_rfl
    _ ≤ _ := by
      rw [add_mul, add_mul, mul_comm (pair p p), mul_comm (pair v v)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left he₁ (pair_nonneg h))
        (mul_le_mul_of_nonneg_left he₂ (pair_nonneg q)))
        (mul_le_mul_of_nonneg_left he₁ (abs_nonneg _))

end Pair

open Strip

variable {T t : ℝ} {u w : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

theorem continuousOn_pair (hu : ContinuousOn (Function.uncurry u) (rect T))
    (hw : ContinuousOn (Function.uncurry w) (rect T)) :
    ContinuousOn (fun r => pair (u r) (w r)) (Ico 0 T) :=
  continuousOn_spaceIntegral (u := fun r x => u r x * w r x) (hu.fun_mul hw)

theorem pair_self_hasDeriv (hu : ContinuousOn (Function.uncurry u) (rect T))
    (hw : ContinuousOn (Function.uncurry w) (rect T))
    (hd : ∀ r ∈ Ico 0 T, ∀ x ∈ Icc 0 π, HasDerivWithinAt (fun s => u s x) (w r x) (Ici 0) r)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => pair (u r) (u r)) (2 * pair (u t) (w t)) (Ici 0) t := by
  have hp : ContinuousOn (Function.uncurry fun r x => 2 * (u r x * w r x)) (rect T) :=
    continuousOn_const.fun_mul (hu.fun_mul hw)
  unfold pair
  rw [← integral_const_mul]
  refine hasDerivWithinAt_spaceIntegral (u := fun r x => u r x * u r x)
    (v := fun r x => 2 * (u r x * w r x)) (hu.fun_mul hu) hp ?_ ht
  intro r hr x hx
  have h := hd r hr x (Ioo_subset_Icc_self hx)
  exact (h.fun_mul h).congr_deriv (by ring)

/-- Coefficient in terms of a continuous representative of the spatial derivative. -/
def stiffness (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + pair (dx T u t) (dx T u t)

/-- Time derivative of the coefficient, including the one-sided initial value. -/
def stiffness' (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * pair (dx T u t) (dx T (velocity u) t)

/-- The comparison energy with coefficient taken from the first solution. -/
def energy (T : ℝ) (u w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  pair (velocity u t - velocity w t) (velocity u t - velocity w t) +
    stiffness T u t * pair (dx T u t - dx T w t) (dx T u t - dx T w t)

/-- The two terms left after spatial integration by parts. -/
def energy' (T : ℝ) (u w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * pair (dx T u t - dx T w t) (dx T u t + dx T w t) *
    pair (velocity u t - velocity w t) (dx T (dx T w) t) +
  stiffness' T u t * pair (dx T u t - dx T w t) (dx T u t - dx T w t)

def rate (T : ℝ) (u w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  pair (dx T u t + dx T w t) (dx T u t + dx T w t) +
    pair (dx T (dx T w) t) (dx T (dx T w) t) + |stiffness' T u t|

theorem continuousOn_dx (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (rect T)) :
    ContinuousOn (Function.uncurry (dx T u)) (rect T) :=
  (smooth_diff hu (0, 1)).continuousOn

theorem stiffness_eq (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    stiffness T u t = 1 + strain (u t) := by
  rw [strain_eq_integral_dx_sq hu.smooth ht]
  simp only [stiffness, pair, sq]

theorem stiffness_ge_one (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : 1 ≤ stiffness T u t :=
  le_add_of_nonneg_right (pair_nonneg _)

theorem stiffness_hasDeriv (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (stiffness T u) (stiffness' T u t) (Ici 0) t :=
  (pair_self_hasDeriv (continuousOn_dx hu.smooth) (continuousOn_dx (smooth_velocity hu.smooth))
    (fun _ hr _ hx => hasDerivWithinAt_dx_time hu.smooth hr hx) ht).const_add 1

theorem acceleration_eq (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    {x : ℝ} (hx : x ∈ Ioo 0 π) :
    acceleration u t x = stiffness T u t * dx T (dx T u) t x := by
  have h := hu.equation t ht x hx
  rw [laplacian_eq_neg_dx_dx hu.smooth ht hx, ← stiffness_eq hu ht] at h
  linear_combination h

/-- The integration by parts has no boundary term since the endpoint velocities
vanish. The remaining force contains the same factor as the difference of the
two coefficients. -/
theorem cancellation (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁)
    (ht : t ∈ Ico 0 T) :
    pair (velocity u t - velocity w t) (acceleration u t - acceleration w t) +
        stiffness T u t * pair (dx T u t - dx T w t)
          (dx T (velocity u) t - dx T (velocity w) t) =
      pair (dx T u t - dx T w t) (dx T u t + dx T w t) *
        pair (velocity u t - velocity w t) (dx T (dx T w) t) := by
  have hu₂ := smooth_diff hu.smooth (0, 1)
  have hw₂ := smooth_diff hw.smooth (0, 1)
  have huₜ := smooth_velocity hu.smooth
  have hwₜ := smooth_velocity hw.smooth
  have huv := (continuousOn_spaceSlice hu.continuousOn_velocity ht).sub
    (continuousOn_spaceSlice hw.continuousOn_velocity ht)
  have hxx := (continuousOn_spaceSlice (continuousOn_dx hu₂) ht).sub
    (continuousOn_spaceSlice (continuousOn_dx hw₂) ht)
  have hxt := (continuousOn_spaceSlice (continuousOn_dx huₜ) ht).sub
    (continuousOn_spaceSlice (continuousOn_dx hwₜ) ht)
  have hb := pair_parts (f := velocity u t - velocity w t) (g := dx T u t - dx T w t)
    (f' := dx T (velocity u) t - dx T (velocity w) t)
    (g' := dx T (dx T u) t - dx T (dx T w) t)
    (fun _ hx => (hasDerivWithinAt_space huₜ ht hx).sub (hasDerivWithinAt_space hwₜ ht hx))
    (fun _ hx => (hasDerivWithinAt_space hu₂ ht hx).sub (hasDerivWithinAt_space hw₂ ht hx))
    hxt hxx
    (by simp [(hu.velocity_boundary ht).1, (hw.velocity_boundary ht).1])
    (by simp [(hu.velocity_boundary ht).2, (hw.velocity_boundary ht).2])
  have hforce := pair_linear (k := acceleration u t - acceleration w t)
    (stiffness T u t) (stiffness T u t - stiffness T w t)
    huv hxx (continuousOn_spaceSlice (continuousOn_dx hw₂) ht) (by
      intro x hx
      simp only [Pi.sub_apply, acceleration_eq hu ht hx, acceleration_eq hw ht hx]
      ring)
  have hcoef : stiffness T u t - stiffness T w t =
      pair (dx T u t - dx T w t) (dx T u t + dx T w t) := by
    rw [stiffness, stiffness, add_sub_add_left_eq_sub]
    exact pair_diff (continuousOn_spaceSlice (continuousOn_dx hu.smooth) ht)
      (continuousOn_spaceSlice (continuousOn_dx hw.smooth) ht)
  rw [hforce, hb, hcoef]
  ring

theorem energy_hasDeriv (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁)
    (ht : t ∈ Ico 0 T) : HasDerivWithinAt (energy T u w) (energy' T u w t) (Ici 0) t := by
  have hv := pair_self_hasDeriv
    (u := fun r => velocity u r - velocity w r)
    (w := fun r => acceleration u r - acceleration w r)
    (hu.continuousOn_velocity.sub hw.continuousOn_velocity)
    (hu.continuousOn_acceleration.sub hw.continuousOn_acceleration)
    (fun r hr x hx => (hu.time r hr x hx).2.sub (hw.time r hr x hx).2) ht
  have hp := pair_self_hasDeriv
    (u := fun r => dx T u r - dx T w r)
    (w := fun r => dx T (velocity u) r - dx T (velocity w) r)
    ((continuousOn_dx hu.smooth).sub (continuousOn_dx hw.smooth))
    ((continuousOn_dx (smooth_velocity hu.smooth)).sub
      (continuousOn_dx (smooth_velocity hw.smooth)))
    (fun _ hr _ hx => (hasDerivWithinAt_dx_time hu.smooth hr hx).sub
      (hasDerivWithinAt_dx_time hw.smooth hr hx)) ht
  apply (hv.fun_add ((stiffness_hasDeriv hu ht).fun_mul hp)).congr_deriv
  unfold energy'
  linear_combination 2 * cancellation hu hw ht

theorem continuousOn_rate (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁) :
    ContinuousOn (rate T u w) (Ico 0 T) := by
  have hsum : ContinuousOn (Function.uncurry fun r => dx T u r + dx T w r) (rect T) :=
    (continuousOn_dx hu.smooth).add (continuousOn_dx hw.smooth)
  have hxx := continuousOn_dx (smooth_diff hw.smooth (0, 1))
  have hc : ContinuousOn (stiffness' T u) (Ico 0 T) :=
    continuousOn_const.mul (continuousOn_pair (continuousOn_dx hu.smooth)
      (continuousOn_dx (smooth_velocity hu.smooth)))
  exact ((continuousOn_pair hsum hsum).add (continuousOn_pair hxx hxx)).add hc.abs

theorem energy_bound (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁)
    (ht : t ∈ Ico 0 T) : |energy' T u w t| ≤ rate T u w t * energy T u w t := by
  have hpu := continuousOn_spaceSlice (continuousOn_dx hu.smooth) ht
  have hpw := continuousOn_spaceSlice (continuousOn_dx hw.smooth) ht
  have huv := (continuousOn_spaceSlice hu.continuousOn_velocity ht).sub
    (continuousOn_spaceSlice hw.continuousOn_velocity ht)
  have hxx := continuousOn_spaceSlice (continuousOn_dx (smooth_diff hw.smooth (0, 1))) ht
  exact force_bound (hpu.sub hpw) huv (hpu.add hpw) hxx (stiffness_ge_one T u t)

theorem energy_nonneg (T : ℝ) (u w : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ energy T u w t :=
  add_nonneg (pair_nonneg _) (mul_nonneg (zero_le_one.trans (stiffness_ge_one T u t))
    (pair_nonneg _))

theorem energy_initial (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁)
    (hT : 0 < T) : energy T u w 0 = 0 := by
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have huv := (continuousOn_spaceSlice hu.continuousOn_velocity hz).sub
    (continuousOn_spaceSlice hw.continuousOn_velocity hz)
  have hup := (continuousOn_spaceSlice (continuousOn_dx hu.smooth) hz).sub
    (continuousOn_spaceSlice (continuousOn_dx hw.smooth) hz)
  have hv : EqOn (velocity u 0 - velocity w 0) 0 (Icc 0 π) := by
    intro x hx
    exact sub_eq_zero.mpr ((hu.initial x hx).2.trans (hw.initial x hx).2.symm)
  have hp : EqOn (dx T u 0 - dx T w 0) 0 (Icc 0 π) := by
    intro x hx
    have hu₀ := (hasDerivWithinAt_space hu.smooth hz hx).congr_of_mem
      (f₁ := u₀) (fun y hy => (hu.initial y hy).1.symm) hx
    have hw₀ := (hasDerivWithinAt_space hw.smooth hz hx).congr_of_mem
      (f₁ := u₀) (fun y hy => (hw.initial y hy).1.symm) hx
    have hs := uniqueDiffOn_Icc pi_pos x hx
    exact sub_eq_zero.mpr ((hu₀.derivWithin hs).symm.trans (hw₀.derivWithin hs))
  rw [energy, (pair_self_eq_zero_iff huv).mpr hv, (pair_self_eq_zero_iff hup).mpr hp]
  simp

/-- Grönwall on a closed interval strictly before the terminal time. -/
theorem energy_zero (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁)
    (ht : t ∈ Ico 0 T) : energy T u w t = 0 := by
  have hs : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_rate hu hw).mono hs)
  have hei : ContinuousOn (energy T u w) (Icc 0 t) := fun _ hr =>
    (energy_hasDeriv hu hw (hs hr)).continuousWithinAt.mono Icc_subset_Ici_self
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := energy' T u w) (K := K) hei _ (energy_initial hu hw (ht.1.trans_lt ht.2)) _
    t (right_mem_Icc.mpr ht.1)
  · intro r hr
    exact (energy_hasDeriv hu hw (hs (Ico_subset_Icc_self hr))).mono (Ici_subset_Ici.mpr hr.1)
  · intro r hr
    have hn := energy_nonneg T u w r
    have hK' := (le_abs_self _).trans (hK r (Ico_subset_Icc_self hr))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn]
    exact (energy_bound hu hw (hs (Ico_subset_Icc_self hr))).trans
      (mul_le_mul_of_nonneg_right hK' hn)

theorem eq_of_energy_zero (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T u₀ u₁)
    (ht : t ∈ Ico 0 T) (he : energy T u w t = 0) {x : ℝ} (hx : x ∈ Icc 0 π) :
    u t x = w t x := by
  have hpp := pair_nonneg (dx T u t - dx T w t)
  have hpp' := (mul_le_mul_of_nonneg_right (stiffness_ge_one T u t) hpp)
  have hvv := pair_nonneg (velocity u t - velocity w t)
  unfold energy at he
  have hz : pair (dx T u t - dx T w t) (dx T u t - dx T w t) = 0 := by
    linarith only [hpp, hpp', hvv, he]
  have hp := (pair_self_eq_zero_iff
    ((continuousOn_spaceSlice (continuousOn_dx hu.smooth) ht).sub
      (continuousOn_spaceSlice (continuousOn_dx hw.smooth) ht))).mp hz
  have heq := (convex_Icc (𝕜 := ℝ) 0 π).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u t - w t) (f' := dx T u t - dx T w t) (C := 0)
    (fun _ hy => (hasDerivWithinAt_space hu.smooth ht hy).sub
      (hasDerivWithinAt_space hw.smooth ht hy))
    (fun y hy => by rw [hp hy]; simp) (left_mem_Icc.mpr pi_pos.le) hx
  simpa [(hu.boundary t ht).1, (hw.boundary t ht).1, sub_eq_zero] using heq

end Comparison

namespace SmoothSolution

variable {T T' : ℝ} {u w : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- A classical solution restricts to any shorter interval starting at zero. -/
theorem restrictTime (hu : SmoothSolution u T u₀ u₁) {S : ℝ} (hST : S ≤ T) :
    SmoothSolution u S u₀ u₁ := by
  have hs : Ico 0 S ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_le hST⟩
  exact {
    smooth := hu.smooth.mono (prod_mono hs (Subset.refl _))
    initial := hu.initial
    boundary := fun t ht => hu.boundary t (hs ht)
    time := fun t ht => hu.time t (hs ht)
    space := fun t ht => hu.space t (hs ht)
    integrable := fun t ht => hu.integrable t (hs ht)
    equation := fun t ht => hu.equation t (hs ht)
  }

/-- Equal initial data determine the solution on the entire common interval
of smooth existence. The two terminal times need not coincide. -/
theorem unique (hu : SmoothSolution u T u₀ u₁) (hw : SmoothSolution w T' u₀ u₁)
    {t x : ℝ} (ht : t ∈ Ico 0 T) (ht' : t ∈ Ico 0 T') (hx : x ∈ Icc 0 π) :
    u t x = w t x := by
  have hu' := hu.restrictTime (min_le_left T T')
  have hw' := hw.restrictTime (min_le_right T T')
  have hm : t ∈ Ico 0 (min T T') := ⟨ht.1, lt_min ht.2 ht'.2⟩
  exact Comparison.eq_of_energy_zero hu' hw' hm (Comparison.energy_zero hu' hw' hm) hx

end SmoothSolution

namespace Comparison

open Strip

variable {T t : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- A representative of the doubled energy on which the chain rule holds
up to the initial time. -/
private def total (T : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  pair (velocity u t) (velocity u t) + (stiffness T u t ^ 2 - 1) / 2

private theorem total_eq (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    total T u t = doubledEnergy u t := by
  rw [total, stiffness_eq hu ht, doubledEnergy]
  simp only [pair, sq]
  ring

private theorem total_hasDeriv (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (total T u) 0 (Ici 0) t := by
  have h₁ := pair_self_hasDeriv hu.continuousOn_velocity hu.continuousOn_acceleration
    (fun r hr x hx => (hu.time r hr x hx).2) ht
  have h₂ := ((((stiffness_hasDeriv hu ht).fun_pow 2).sub_const 1).div_const 2)
  have hv := smooth_velocity hu.smooth
  have hp := smooth_diff hu.smooth (0, 1)
  have he : pair (velocity u t) (acceleration u t) =
      stiffness T u t * pair (velocity u t) (dx T (dx T u) t) := by
    unfold pair
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [acceleration_eq hu ht hx]
    ring
  have hb := pair_parts (f := velocity u t) (g := dx T u t)
    (f' := dx T (velocity u) t) (g' := dx T (dx T u) t)
    (fun _ hx => hasDerivWithinAt_space hv ht hx) (fun _ hx => hasDerivWithinAt_space hp ht hx)
    (continuousOn_spaceSlice (continuousOn_dx hv) ht)
    (continuousOn_spaceSlice (continuousOn_dx hp) ht)
    (hu.velocity_boundary ht).1 (hu.velocity_boundary ht).2
  apply (h₁.fun_add h₂).congr_deriv
  rw [he, hb, stiffness']
  norm_num
  ring

end Comparison

open Comparison in
/-- Energy conservation follows from the strip equation and zero boundary
values for every classical solution, including at the initial time. -/
theorem SmoothSolution.conserved {T t : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T) :
    doubledEnergy u t = doubledEnergy u 0 := by
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hb := (convex_Ico (𝕜 := ℝ) 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := total T u) (f' := fun _ => 0) (C := 0)
    (fun _ hr => (total_hasDeriv hu hr).mono Ico_subset_Ici_self)
    (fun _ _ => by simp) hz ht
  simpa [total_eq hu ht, total_eq hu hz, sub_eq_zero] using hb

end Kirchhoff
