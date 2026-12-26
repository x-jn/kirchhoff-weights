module

public import Kirchhoff.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A bounded smooth constitutive law on the same trajectory

A primitive of a smooth cutoff leaves the classical coefficient unchanged up to
one unit beyond the energy bound. Both the equation and the value of the
conserved energy then transfer to the bounded law.
-/

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

/-- A law on the nonnegative axis with a smooth, uniformly positive and bounded
extension a little to the left of zero. -/
def IsBoundedLaw (m : ℝ → ℝ) : Prop :=
  ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ ContDiffOn ℝ ∞ m (Ioi (-δ)) ∧
    ∀ s ∈ Ioi (-δ), c ≤ m s ∧ m s ≤ C

/-- The doubled energy uses the primitive of the actual constitutive law. -/
def lawEnergy (m : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) + ∫ s in (0 : ℝ)..strain (u t), m s

/-- The classical solution conditions with a specified constitutive law. -/
structure SmoothLawSolution (m : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (T : ℝ) (u₀ u₁ : ℝ → ℝ) :
    Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi)
  initial : ∀ x ∈ Icc 0 Real.pi, u 0 x = u₀ x ∧ velocity u 0 x = u₁ x
  boundary : ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t Real.pi = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasDerivWithinAt (fun r => u r x) (velocity u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => velocity u r x) (acceleration u t x) (Ici 0) t
  space : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  integrable : ∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => velocity u t x ^ 2) (Ioo 0 Real.pi)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    acceleration u t x + m (strain (u t)) * laplacian (u t) x = 0

/-- Blow-up for one specified law at one specified doubled energy. -/
def LawBlowup (m : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧
    (∀ k : ℕ, InDomain (k : ℝ) u₀ ∧ InDomain (k : ℝ) u₁) ∧
    SmoothLawSolution m u T u₀ u₁ ∧
    (∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, lawEnergy m u t = E) ∧
    NoStrongTrace u T ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop

/-- Existence for some smooth bounded law at some positive doubled energy. -/
def BoundedLawBlowup : Prop :=
  ∃ m : ℝ → ℝ, IsBoundedLaw m ∧ ∃ E : ℝ, 0 < E ∧ LawBlowup m E

/-- Smooth transition from slope one to slope zero over the unit interval
starting at `E + 1`. -/
def flattenSlope (E r : ℝ) : ℝ :=
  Real.smoothTransition (E + 2 - r)

/-- The cutoff changes the slope of the constitutive law. -/
def flattenLaw (E s : ℝ) : ℝ :=
  1 + ∫ r in (0 : ℝ)..s, flattenSlope E r

theorem flattenSlope_contDiff (E : ℝ) : ContDiff ℝ ∞ (flattenSlope E) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem flattenLaw_hasDerivAt (E s : ℝ) :
    HasDerivAt (flattenLaw E) (flattenSlope E s) s := by
  have hc := (flattenSlope_contDiff E).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).const_add 1

theorem flattenLaw_contDiff (E : ℝ) : ContDiff ℝ ∞ (flattenLaw E) := by
  have hd : deriv (flattenLaw E) = flattenSlope E :=
    funext fun s => (flattenLaw_hasDerivAt E s).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun s => (flattenLaw_hasDerivAt E s).differentiableAt,
    hd.symm ▸ flattenSlope_contDiff E⟩

variable {E s : ℝ}

/-- The original affine law is unchanged on the attained range and a neighborhood of it. -/
theorem flattenLaw_eq (hE : 0 ≤ E) (hs : s ≤ E + 1) :
    flattenLaw E s = 1 + s := by
  have h : EqOn (flattenSlope E) (fun _ => (1 : ℝ)) [[0, s]] := by
    intro r hr
    have hr' := hr.2.trans (max_le (by linarith : (0 : ℝ) ≤ E + 1) hs)
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [flattenLaw, intervalIntegral.integral_congr h, integral_one, sub_zero]

theorem flattenLaw_constant (hs : E + 2 ≤ s) :
    flattenLaw E s = flattenLaw E (E + 2) := by
  have hc := (flattenSlope_contDiff E).continuous
  have h : EqOn (flattenSlope E) (fun _ => (0 : ℝ)) [[E + 2, s]] := by
    rw [uIcc_of_le hs]
    intro r hr
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr.1)
  rw [flattenLaw, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (E + 2)) (hc.intervalIntegrable (E + 2) s),
    intervalIntegral.integral_congr h, intervalIntegral.integral_const, smul_zero, add_zero]
  rfl

theorem flattenLaw_bounds (hs : 0 ≤ s) :
    1 ≤ flattenLaw E s ∧ flattenLaw E s ≤ 1 + s := by
  unfold flattenLaw
  constructor
  · exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs
      (fun _ _ => Real.smoothTransition.nonneg _))
  · have h : (∫ r in (0 : ℝ)..s, flattenSlope E r) ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs
        ((flattenSlope_contDiff E).continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun _ _ => Real.smoothTransition.le_one _)
    rw [integral_one, sub_zero] at h
    exact add_le_add_right h _

theorem flattenLaw_isBoundedLaw (hE : 0 ≤ E) : IsBoundedLaw (flattenLaw E) := by
  refine ⟨1 / 2, 1 / 2, E + 3, by norm_num, by norm_num,
    (flattenLaw_contDiff E).contDiffOn, ?_⟩
  intro s hs
  have hs' : -(1 / 2) < s := hs
  rcases le_total s 0 with h | h
  · rw [flattenLaw_eq hE (by linarith)]
    constructor <;> linarith
  · rcases le_total s (E + 2) with h' | h'
    · obtain ⟨hl, hu⟩ := flattenLaw_bounds (E := E) h
      constructor <;> linarith
    · rw [flattenLaw_constant h']
      obtain ⟨hl, hu⟩ := flattenLaw_bounds (E := E) (s := E + 2) (by linarith)
      constructor <;> linarith

/-- The primitive on the attained range is the quadratic expression in the classical energy. -/
theorem flattenLaw_integral (hs : 0 ≤ s) (hsE : s ≤ E) :
    (∫ r in (0 : ℝ)..s, flattenLaw E r) = s + s ^ 2 / 2 := by
  have h : EqOn (flattenLaw E) (fun r => 1 + r) [[0, s]] := by
    rw [uIcc_of_le hs]
    intro r hr
    exact flattenLaw_eq (hs.trans hsE) (by linarith [hr.2])
  have hone : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 s :=
    continuous_const.intervalIntegrable _ _
  have hid : IntervalIntegrable (fun r : ℝ => r) volume 0 s :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_add hone hid,
    integral_one, integral_id]
  ring

variable {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T t : ℝ}

theorem strain_nonneg (f : ℝ → ℝ) : 0 ≤ strain f :=
  integral_nonneg fun _ => sq_nonneg _

theorem strain_le_doubledEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) :
    strain (u t) ≤ doubledEnergy u t := by
  have hk : 0 ≤ ∫ x in Ioo 0 Real.pi, velocity u t x ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  exact (le_add_of_nonneg_left hk).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num)))

/-- Energy bounds suffice to change the law without changing the solution. -/
theorem SmoothSolution.toFlattenLaw (hu : SmoothSolution u T u₀ u₁)
    (hE : ∀ t ∈ Ico 0 T, doubledEnergy u t ≤ E) :
    SmoothLawSolution (flattenLaw E) u T u₀ u₁ ∧
      ∀ t ∈ Ico 0 T, lawEnergy (flattenLaw E) u t = doubledEnergy u t := by
  have hb (t : ℝ) (ht : t ∈ Ico 0 T) : strain (u t) ≤ E :=
    (strain_le_doubledEnergy u t).trans (hE t ht)
  constructor
  · refine ⟨hu.smooth, hu.initial, hu.boundary, hu.time, hu.space, hu.integrable, ?_⟩
    intro t ht x hx
    have hs := hb t ht
    rw [flattenLaw_eq ((strain_nonneg _).trans hs) (by linarith)]
    exact hu.equation t ht x hx
  · intro t ht
    rw [lawEnergy, flattenLaw_integral (strain_nonneg _) (hb t ht), doubledEnergy, add_assoc]

private theorem ae_zero_of_sq_integral {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x ^ 2) (Ioo 0 Real.pi))
    (hzero : (∫ x in Ioo 0 Real.pi, f x ^ 2) = 0) :
    f =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0 := by
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf).mp hzero
  exact ha.mono fun x hx => sq_eq_zero_iff.mp hx

/-- A vanishing strain forces a spatially constant profile, hence a zero Dirichlet profile. -/
theorem SmoothSolution.eq_zero_of_strain_eq_zero (hu : SmoothSolution u T u₀ u₁)
    (ht : t ∈ Ico 0 T) (hs : strain (u t) = 0) :
    EqOn (u t) 0 (Ioo 0 Real.pi) := by
  have hd : ContinuousOn (deriv (u t)) (Ioo 0 Real.pi) :=
    fun x hx => (hu.space t ht x hx).2.continuousAt.continuousWithinAt
  have hall : EqOn (deriv (u t)) 0 (Ioo 0 Real.pi) :=
    Measure.eqOn_of_ae_eq (ae_zero_of_sq_integral (hu.integrable t ht).1 hs) hd
      continuousOn_const (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
  intro x hx
  have hc : ContinuousOn (u t) (Icc 0 x) :=
    hu.smooth.continuousOn.comp (f := fun y => (t, y))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨ht, hy.1, hy.2.trans hx.2.le⟩)
  obtain ⟨c, hc', heq⟩ := exists_hasDerivAt_eq_slope (u t) (deriv (u t)) hx.1 hc
    (fun y hy => (hu.space t ht y ⟨hy.1, hy.2.trans hx.2⟩).1)
  have hz : deriv (u t) c = 0 := hall ⟨hc'.1, hc'.2.trans hx.2⟩
  rw [hz, (hu.boundary t ht).1, sub_zero, sub_zero] at heq
  exact (div_eq_zero_iff.mp heq.symm).resolve_right hx.1.ne'

/-- Failure of a strong trace forces the conserved energy to be positive. -/
theorem SmoothSolution.energy_pos_of_noStrongTrace (hu : SmoothSolution u T u₀ u₁)
    (hT : 0 < T) (hE : ∀ t ∈ Ico 0 T, doubledEnergy u t = E) (htr : NoStrongTrace u T) :
    0 < E := by
  by_contra! h
  have hcoeff (t : ℝ) (ht : t ∈ Ico 0 T) (n : ℕ) :
      coeff (u t) n = 0 ∧ coeff (velocity u t) n = 0 := by
    have hs : strain (u t) = 0 :=
      le_antisymm ((strain_le_doubledEnergy u t).trans ((hE t ht).trans_le h)) (strain_nonneg _)
    have hk : (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
      simpa [doubledEnergy, hs] using (hE t ht).trans_le h
    have hz := hu.eq_zero_of_strain_eq_zero ht hs
    have hv := ae_zero_of_sq_integral (hu.integrable t ht).2 hk
    constructor
    · exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        mul_eq_zero_of_left (hz hx) _
    · exact integral_eq_zero_of_ae (hv.mono fun x hx => mul_eq_zero_of_left hx _)
  apply (htr 0 0 (by simp)).2
  refine tendsto_const_nhds.congr' ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).mono ?_)
  intro t ht
  have hzero : energyDiff u t 0 0 = 0 := by
    funext n
    simp [energyDiff, (hcoeff t ht n).1, (hcoeff t ht n).2]
  simp [hzero]

/-- The existential part of Appendix C follows from classical blow-up alone.
The law is constructed from the energy of the witnessing trajectory. -/
theorem boundedLaw_of_classical (h : ClassicalBlowup) : BoundedLawBlowup := by
  obtain ⟨T, u₀, u₁, u, hT, hdata, hu, hdom, hE, htr, hdiv⟩ := h
  have hpos := hu.energy_pos_of_noStrongTrace hT hE htr
  obtain ⟨hsol, hlaw⟩ := hu.toFlattenLaw (E := doubledEnergy u 0) fun t ht => (hE t ht).le
  exact ⟨flattenLaw (doubledEnergy u 0), flattenLaw_isBoundedLaw hpos.le,
    doubledEnergy u 0, hpos, T, u₀, u₁, u, hT, hdata, hsol, hdom,
    fun t ht => (hlaw t ht).trans (hE t ht), htr, hdiv⟩

end Kirchhoff
