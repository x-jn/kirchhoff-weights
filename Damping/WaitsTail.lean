module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive tails for the damped waiting times

The finite criterion is expressed with `IntegrableOn`. All uses of tail integrals
below have a proof of integrability on the relevant half-line. The tail density
contains `1 + φ`, whereas the dichotomy contains `φ + γ`.
-/

noncomputable section
namespace Damping.Waits

open Filter MeasureTheory Set Topology

/-- Density of the auxiliary tail in Lemma 3.3. -/
def density (γ φ : ℝ → ℝ) (x : ℝ) : ℝ := (1 + γ x) * (1 + φ x) / x ^ 2

/-- Auxiliary tail, evaluated only at `x ≥ 1` in the construction. -/
def tail (γ φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in Ioi x, density γ φ r

/-- A single integrable majorant for the auxiliary density and short-wait cost.
The constant absorbs `(log r)^4 ≤ 4096 r^(1/2)` on the integration domain. -/
def envelope (γ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (4098 * x ^ (1 / 2 : ℝ) + 4 * ((1 + γ x) * (φ x + γ x))) / x ^ 2

variable {γ φ : ℝ → ℝ} {x y : ℝ}

theorem envelope_integrable
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1)) :
    IntegrableOn (envelope γ φ) (Ioi 1) := by
  have hp : IntegrableOn (fun r : ℝ => r ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  unfold IntegrableOn at *
  refine ((hp.const_mul 4098).add (hfin.const_mul 4)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := zero_lt_one.trans (mem_Ioi.mp hr)
  dsimp only [envelope, Pi.add_apply]
  rw [show (-(3 / 2) : ℝ) = 1 / 2 - ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_sub_natCast hr0.ne']
  ring

theorem density_bounds (hγ0 : ∀ r ≥ 0, 0 ≤ γ r) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hx : 1 ≤ x) : 1 / x ^ 2 ≤ density γ φ x ∧ density γ φ x ≤ envelope γ φ x := by
  have hg := hγ0 x (zero_le_one.trans hx)
  have hf := hφ0 x hx
  have hp := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
  unfold density envelope
  constructor <;> apply div_le_div_of_nonneg_right _ (sq_nonneg x)
  · nlinarith
  · nlinarith [mul_nonneg hg hf, sq_nonneg (γ x)]

private theorem measurable_tail_input {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 1)) :
    AEMeasurable f (volume.restrict (Ioi 1)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
  have hm : Monotone (fun z : Ioi (1 : ℝ) => f z) :=
    fun x y hz => hf (mem_Ioi.mp x.property).le (mem_Ioi.mp y.property).le hz
  exact hm.measurable

theorem density_integrable (hγ : MonotoneOn γ (Ici 0)) (hγ0 : ∀ r ≥ 0, 0 ≤ γ r)
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hfin : IntegrableOn (fun r : ℝ => (1 + γ r) * (φ r + γ r) / r ^ 2) (Ioi 1)) :
    IntegrableOn (density γ φ) (Ioi 1) := by
  have hg := measurable_tail_input (hγ.mono (Ici_subset_Ici.mpr zero_le_one))
  have hf := measurable_tail_input hφ
  have hi := envelope_integrable hfin
  unfold IntegrableOn at *
  apply hi.mono'
  · exact (((aemeasurable_const.add hg).mul (aemeasurable_const.add hf)).div
      (measurable_id.pow_const (2 : ℕ)).aemeasurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hb := density_bounds hγ0 hφ0 (mem_Ioi.mp hr).le
    rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : 0 ≤ 1 / r ^ 2).trans hb.1)]
    exact hb.2

/-- Tail differences are integrals over disjoint half-open shells. -/
theorem tail_difference {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) (hx : 1 ≤ x) (hxy : x ≤ y) :
    (∫ r in Ioi x, f r) - (∫ r in Ioi y, f r) = ∫ r in Ioc x y, f r := by
  rw [← intervalIntegral.integral_of_le hxy, sub_eq_iff_eq_add]
  exact (intervalIntegral.integral_interval_add_Ioi
    (hf.mono_set (Ioi_subset_Ioi hx)) (hf.mono_set (Ioi_subset_Ioi (hx.trans hxy)))).symm

/-- Lower bound on a shell. A constant lower bound for the density on
`(x,y]` suffices, so the exact value of the integral of `r⁻²` is unnecessary. -/
theorem shell_lower {f : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f (Ioi 1))
    (hx : 1 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c)
    (hl : ∀ r ∈ Ioc x y, c / r ^ 2 ≤ f r) :
    (y - x) * (c / y ^ 2) ≤ (∫ r in Ioi x, f r) - (∫ r in Ioi y, f r) := by
  rw [tail_difference hf hx hxy]
  have hI : IntegrableOn f (Ioc x y) := hf.mono_set (fun _ hr => hx.trans_lt hr.1)
  calc
    _ = ∫ _r in Ioc x y, c / y ^ 2 := by
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hxy), smul_eq_mul]
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const) hI measurableSet_Ioc ?_
      intro r hr
      have hr0 : 0 < r := (zero_lt_one.trans_le hx).trans hr.1
      exact (div_le_div_of_nonneg_left hc (sq_pos_of_pos hr0)
        (pow_le_pow_left₀ hr0.le hr.2 2)).trans (hl r hr)

theorem tail_antitone (hγ0 : ∀ r ≥ 0, 0 ≤ γ r) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hi : IntegrableOn (density γ φ) (Ioi 1)) : AntitoneOn (tail γ φ) (Ici 1) := by
  intro x hx y _ hxy
  rw [← sub_nonneg, tail, tail, tail_difference hi hx hxy]
  refine setIntegral_nonneg measurableSet_Ioc ?_
  intro r hr
  exact (by positivity : 0 ≤ 1 / r ^ 2).trans (density_bounds hγ0 hφ0 (hx.trans hr.1.le)).1

theorem tail_pos (hγ0 : ∀ r ≥ 0, 0 ≤ γ r) (hφ0 : ∀ r ≥ 1, 0 ≤ φ r)
    (hi : IntegrableOn (density γ φ) (Ioi 1)) (x : ℝ) (hx : 1 ≤ x) :
    0 < tail γ φ x := by
  have hxy : x ≤ x + 1 := by linarith
  have h1 := shell_lower hi hx hxy zero_le_one
    (fun _ hr => (density_bounds hγ0 hφ0 (hx.trans hr.1.le)).1)
  have h2 : 0 ≤ tail γ φ (x + 1) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    exact (by positivity : 0 ≤ 1 / r ^ 2).trans
      (density_bounds hγ0 hφ0 ((hx.trans hxy).trans (mem_Ioi.mp hr).le)).1
  change (x + 1 - x) * (1 / (x + 1) ^ 2) ≤ tail γ φ x - tail γ φ (x + 1) at h1
  have hp : 0 < (x + 1 - x) * (1 / (x + 1) ^ 2) := by
    rw [add_sub_cancel_left]
    positivity
  exact lt_of_le_of_lt h2 (sub_pos.mp (hp.trans_le h1))

/-- The integrability hypothesis ensures the integrals are genuine tails. -/
theorem tail_tendsto_zero (hi : IntegrableOn (density γ φ) (Ioi 1)) :
    Tendsto (tail γ φ) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 1 hi (tendsto_id (α := ℝ))
  have ht := h.const_sub (∫ r in Ioi 1, density γ φ r)
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  change (∫ r in Ioi 1, density γ φ r) - (∫ r in (1 : ℝ)..x, density γ φ r) = _
  rw [sub_eq_iff_eq_add', tail]
  exact (intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi hx))).symm

end Damping.Waits
