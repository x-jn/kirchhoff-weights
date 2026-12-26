module

public import Damping.ArcsProfile
public import Weights.OldPeriod

@[expose] public section

/-!
# Marked periods and the velocity that is absent from section coordinates

The active velocities include the low label. They are the velocities
on the ideal undamped orbit even when the damping assigned to this
label in the loss is positive. Only the old passive pairs obey damped
linear equations during the prediction.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Set Damping.Arcs Weights.Old
open Gevrey.Averaging (Admissible)
open MeasureTheory

structure Orbit (ι : Type*) where
  duration : ℝ
  coeff : ℝ → ℝ
  active : Finset ι
  low : ι
  low_active : low ∈ active
  v : ι → ℝ → ℝ

variable {ι : Type*}

def Orbit.period (p : Orbit ι) : Period := Period.ofPhysical p.coeff p.duration

/-- Input bounds for the ideal family in units of the current edge. -/
structure Orbit.Regular (p : Orbit ι) (M : ℝ) : Prop where
  time : Admissible M p.duration
  cont : Continuous p.coeff
  control : Control M p.duration p.coeff
  velocity : ∀ i ∈ p.active, ContinuousOn (p.v i) (Icc 0 p.duration)
  kinetic : ∀ t ∈ Icc 0 p.duration, mass p.active p.v t ≤ M

variable {p : Orbit ι} {H M β : ℝ} {ρ : ι → ℝ} {x : ι → ℝ → ℝ}

/-- Recover these bounds from the undamped active equations and the
initial energy on one period. The weight in the auxiliary arc estimate
is zero because all coordinates here are active. -/
theorem Orbit.regular_of_ideal
    (h : Damping.Arcs.Window p.active β H p.duration 0 (fun _ => 0) ρ (fun _ => 0))
    (hsol : IsArc p.active β ρ (fun _ => 0) x p.v (Icc 0 p.duration))
    (hE : energy p.active β x p.v 0 ≤ H)
    (hc : p.coeff = stiffness p.active β x)
    (hcont : Continuous p.coeff) (ht : Admissible M p.duration)
    (hM : ceiling H ≤ M) : p.Regular M := by
  have hb := h.bounded hsol hE (by simp)
  refine ⟨ht, hcont, by rw [hc]; exact hb.control.enlarge hM, ?_, ?_⟩
  · intro i hi t ht'
    exact (hsol t ht' i hi).2.continuousWithinAt
  · intro t ht'
    have hh := hb.energy_le ht'
    have hv : 0 ≤ potential β (mass p.active x t) := by
      have := h.beta
      have := mass_nonneg p.active x t
      unfold potential
      positivity
    exact (le_add_of_nonneg_right hv).trans (hh.trans ((ceiling_ge h.pos.le).trans hM))

theorem Orbit.Regular.valid (h : p.Regular M) : Period.Valid M p.period := by
  refine Period.Valid.of_physical h.cont h.time h.control.one ?_
  intro t ht
  exact ⟨(inv_le_iff_one_le_mul₀ h.control.pos).mpr (by rw [mul_comm]; exact h.control.lower t ht),
    h.control.upper t ht⟩

/-- A physical stage has an individual scale for each label. -/
structure Scale (ι : Type*) where
  β : ℝ
  old : Finset ι
  ρ : ι → ℝ
  tilt : ι → ℝ

def Scale.d (b : Scale ι) (i : ι) := b.ρ i * b.tilt i

/-- The active part of the model loss, including the low label at all
times during the full period. -/
def activeLoss (b : Scale ι) (p : Orbit ι) : ℝ :=
  loss p.active b.d p.v 0 p.duration

theorem Orbit.Regular.active_rate (h : p.Regular M) (b : Scale ι) :
    ContinuousOn (rate p.active b.d p.v) (Icc 0 p.duration) :=
  continuousOn_const.mul (continuousOn_finsetSum _ fun i hi =>
    continuousOn_const.mul ((h.velocity i hi).pow 2))

theorem Orbit.Regular.low_loss (h : p.Regular M) {b : Scale ι}
    (hd : ∀ i ∈ p.active, 0 ≤ b.d i) :
    IntervalIntegrable (fun t => 4 * b.d p.low * p.v p.low t ^ 2) volume 0 p.duration ∧
    (∫ t in (0:ℝ)..p.duration, 4 * b.d p.low * p.v p.low t ^ 2) ≤ activeLoss b p := by
  have ht := h.control.time
  have hi : IntervalIntegrable (fun t => 4 * b.d p.low * p.v p.low t ^ 2)
      volume 0 p.duration :=
    (continuousOn_const.mul ((h.velocity p.low p.low_active).pow 2)).intervalIntegrable_of_Icc ht
  refine ⟨hi, intervalIntegral.integral_mono_on ht hi
    ((h.active_rate b).intervalIntegrable_of_Icc ht) ?_⟩
  intro t _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => b.d i * p.v i t ^ 2) (fun i hi => mul_nonneg (hd i hi) (sq_nonneg _))
    p.low_active) (by norm_num)

end Kirchhoff.Unified.Forecast
