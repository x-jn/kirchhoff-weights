module

public import Unified.ForecastFrame
public import Unified.ForecastRates
public import Damping.ArcsTransmission

@[expose] public section

/-!
# Evolution within a complete marked period

The propagator is the same original damped operator used in the
arc estimates. Its control on the whole interval gives a kinetic
bound for the loss. At the terminal time the motion is first order
in the relative frequency.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs Weights.Old.Period Set

variable {ι : Type*}

structure Data (b : Scale ι) (M r : ℝ) (ε : ι → ℝ) : Prop where
  large : Real.exp 1 ≤ M
  radius : 0 ≤ r
  slow : ∀ i ∈ b.old, Slow (2*M) (b.ρ i)
  tilt : ∀ i ∈ b.old, 0 ≤ b.tilt i
  shear : ∀ i ∈ b.old, b.tilt i ^ 2 ≤ (2*M)⁻¹
  oldDrag : ∀ i ∈ b.old, b.d i ≤ r
  cutoff : ∀ i ∈ b.old, ε i ≤ 1
  mass : ∑ i ∈ b.old, ε i ^ 4 ≤ 1
  motion : ∑ i ∈ b.old, b.ρ i * ε i ^ 4 ≤ r

/-- The two marks have independent period families. Damping affects
the loss, but the active velocities are those of the reference. -/
structure Guide (b : Scale ι) (P : Parameter → Orbit ι)
    (K : Set Parameter) (M r L : ℝ) : Prop where
  regular : ∀ q ∈ K, (P q).Regular M
  move : ∀ x ∈ K, ∀ y ∈ K, Close (P x).period (P y).period (L * ‖x-y‖)
  damp : ∀ q ∈ K, ∀ i ∈ (P q).active, 0 ≤ b.d i ∧ b.d i ≤ r
  apart : ∀ q ∈ K, Disjoint (P q).active b.old

variable {b : Scale ι} {p : Orbit ι} {P : Parameter → Orbit ι} {K : Set Parameter}
    {ε : ι → ℝ} {M r L : ℝ} {i : ι} {t : ℝ}

theorem Guide.periods (h : Guide b P K M r L) :
    Periods (fun x => (P x).period) K M L :=
  ⟨fun x hx => (h.regular x hx).valid, h.move⟩

theorem Data.one (h : Data b M r ε) : 1 ≤ M :=
  (Real.one_le_exp zero_le_one).trans h.large

theorem Data.old_damp (h : Data b M r ε) (hi : i ∈ b.old) :
    0 ≤ b.d i ∧ b.d i ≤ r :=
  ⟨mul_nonneg (h.slow i hi).1.le (h.tilt i hi), h.oldDrag i hi⟩

theorem Data.old_slow (h : Data b M r ε) (hi : i ∈ b.old) : b.d i ≤ b.ρ i :=
  mul_le_of_le_one_right (h.slow i hi).1.le
    (le_trans (le_abs_self _) (Damping.Transfer.small_shear h.one (h.shear i hi)))

theorem trace_op (b : Scale ι) (p : Orbit ι) (s : State ι) (i : ι) (t : ℝ) :
    trace b p s i t = Oop (b.tilt i) p.coeff (b.ρ i) t (s.z i) := by
  unfold trace advance Oop Rop
  rw [neg_mul]
  rfl

@[simp] theorem trace_zero (hc : Continuous p.coeff) (b : Scale ι) (s : State ι) (i : ι) :
    trace b p s i 0 = s.z i := by
  rw [trace_op, Oop.zero hc]
  rfl

theorem trace_solves (hc : Continuous p.coeff) (b : Scale ι) (s : State ι) (i : ι) :
    Damped p.duration (b.ρ i) (b.d i) p.coeff (fun t => (trace b p s i t).1)
      (passiveV b p s i) := by
  change Damped _ _ _ _ _ (fun t => (trace b p s i t).2)
  simp only [trace_op]
  exact Oop.solves hc (rfl : b.d i = b.ρ i * b.tilt i) p.duration (s.z i)

theorem trace_bound (h : Data b M r ε) (hp : p.Regular M) (s : State ι)
    (hi : i ∈ b.old) (ht : t ∈ Icc 0 p.duration) :
    ‖trace b p s i t‖ ≤ factor M M * ‖s.z i‖ := by
  rw [trace_op]
  exact (Oop _ _ _ _).le_of_opNorm_le
    ((hp.control.original hp.cont ht (h.old_damp hi).1).trans
      (factor_le hp.control.pos.le hp.time.2)) _

theorem trace_change (h : Data b M r ε) (hp : p.Regular M) (s : State ι)
    (hi : i ∈ b.old) :
    ‖trace b p s i p.duration - s.z i‖ ≤ changeCap M * b.ρ i * ‖s.z i‖ := by
  have hd := (h.old_damp hi).1
  have hρ := (h.slow i hi).1.le
  have hT := hp.control.time
  have hM := hp.control.pos.le
  have hF := factor_nonneg hM p.duration
  have hG := factor_nonneg hM M
  have hΔ := hp.control.damped_increment hd (trace_solves hp.cont b s i)
    (right_mem_Icc.mpr hT) (left_mem_Icc.mpr hT)
  change ‖trace b p s i p.duration - trace b p s i 0‖ ≤
    (|b.ρ i| * (1+M) + 2 * |b.d i|) * (factor M p.duration * ‖trace b p s i 0‖) *
      |p.duration - 0| at hΔ
  rw [trace_zero hp.cont, abs_of_nonneg hd, abs_of_nonneg hρ,
    sub_zero, abs_of_nonneg hT] at hΔ
  calc
    _ ≤ _ := hΔ
    _ ≤ (b.ρ i * (1+M) + 2 * b.ρ i) * (factor M M * ‖s.z i‖) * M :=
      mul_le_mul (mul_le_mul (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (h.old_slow hi) (by norm_num)))
        (mul_le_mul_of_nonneg_right (factor_le hM hp.time.2) (norm_nonneg _))
        (by positivity) (by positivity)) hp.time.2 hT (by positivity)
    _ = _ := by unfold changeCap; ring

end Kirchhoff.Unified.Forecast
