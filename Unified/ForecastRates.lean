module

public import Unified.ForecastOrbit
public import Unified.ForecastDrift

@[expose] public section

/-!
# Rates for the forecast

All constants in these bounds depend only on the common data bound
and the fixed stiffness. The count of passive labels does not enter.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs Set MeasureTheory

def lossCap (M : ℝ) : ℝ := 4 * M * (M + factor M M ^ 2)

def changeCap (M : ℝ) : ℝ := (1+M+2) * factor M M * M

def drift (β M : ℝ) : ℝ := pace β (lossCap M) (factor M M) (changeCap M)

variable {ι : Type*} {M T r : ℝ}

theorem lossCap_nonneg (hM : 0 ≤ M) : 0 ≤ lossCap M := by
  unfold lossCap
  positivity

theorem changeCap_nonneg (hM : 0 ≤ M) : 0 ≤ changeCap M := by
  have := factor_nonneg hM M
  unfold changeCap
  positivity

theorem drift_nonneg (β : ℝ) (hM : 0 ≤ M) : 0 ≤ drift β M :=
  pace_nonneg β (lossCap_nonneg hM) (factor_nonneg hM M) (changeCap_nonneg hM)

theorem factor_le (hM : 0 ≤ M) (ht : T ≤ M) : factor M T ≤ factor M M := by
  unfold factor
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (sq_nonneg _))) (by positivity)

theorem rate_ceiling {I : Finset ι} {d : ι → ℝ} {v : ι → ℝ → ℝ}
    {t B : ℝ} (hr : 0 ≤ r) (hd : ∀ i ∈ I, d i ≤ r) (hB : mass I v t ≤ B) :
    rate I d v t ≤ 4 * (r * B) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hr)
  rw [mass, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)

/-- A single full-period integral. Its two summands can be separated
without invoking any convention for integrals of nonintegrable maps. -/
theorem integrated {b : Scale ι} {p : Orbit ι} {w : ι → ℝ → ℝ}
    (h : p.Regular M) (hr : 0 ≤ r)
    (ha : ∀ i ∈ p.active, 0 ≤ b.d i ∧ b.d i ≤ r)
    (ho : ∀ i ∈ b.old, 0 ≤ b.d i ∧ b.d i ≤ r)
    (hc : ∀ i ∈ b.old, ContinuousOn (w i) (Icc 0 p.duration))
    (hm : ∀ t ∈ Icc 0 p.duration, mass b.old w t ≤ factor M M ^ 2) :
    let A := rate p.active b.d p.v
    let O := rate b.old b.d w
    let Z := ∫ t in (0:ℝ)..p.duration, A t + O t
    IntervalIntegrable A volume 0 p.duration ∧ IntervalIntegrable O volume 0 p.duration ∧
    IntervalIntegrable (fun t => A t + O t) volume 0 p.duration ∧
    Z = activeLoss b p + loss b.old b.d w 0 p.duration ∧ 0 ≤ Z ∧ Z ≤ lossCap M * r := by
  intro A O Z
  have ht := h.control.time
  have ha' := (h.active_rate b).intervalIntegrable_of_Icc (μ := volume) ht
  have hc' : ContinuousOn O (Icc 0 p.duration) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i hi =>
      continuousOn_const.mul ((hc i hi).pow 2))
  have ho' := hc'.intervalIntegrable_of_Icc (μ := volume) ht
  have hi := ha'.add ho'
  refine ⟨ha', ho', hi, intervalIntegral.integral_add ha' ho', ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg ht (fun t _ =>
      add_nonneg (rate_nonneg (fun i hi => (ha i hi).1) p.v t)
        (rate_nonneg (fun i hi => (ho i hi).1) w t))
  · let C := 4 * (r * M) + 4 * (r * factor M M ^ 2)
    have hM := h.control.pos.le
    have hC : 0 ≤ C := by unfold C; positivity
    have hle (t : ℝ) (ht : t ∈ Icc 0 p.duration) : A t + O t ≤ C :=
      add_le_add (rate_ceiling hr (fun i hi => (ha i hi).2) (h.kinetic t ht))
        (rate_ceiling hr (fun i hi => (ho i hi).2) (hm t ht))
    have hh := intervalIntegral.integral_mono_on ht hi (g := fun _ => C)
      intervalIntegrable_const hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right h.time.2 hC).trans_eq
      (by unfold C lossCap; ring))

end Kirchhoff.Unified.Forecast
