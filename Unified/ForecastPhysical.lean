module

public import Unified.ForecastOrbit
public import Weights.OldModel
public import Unified.StageDamping

@[expose] public section

/-!
# The two time variables

A single scale λ is used for an entire edge. A period specified in
the next generation is read with speed χ, including on the auxiliary
flight. The damping-to-frequency ratio is unchanged. The charge
equals the integral on the corresponding interval of physical time.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs Damping.Waits Weights.Old Real

variable {ι : Type*} {L χ : ℝ} {ω : ι → ℝ} {γ : ℝ → ℝ}

def physical (β L : ℝ) (I : Finset ι) (ω : ι → ℝ) (γ : ℝ → ℝ) : Scale ι :=
  ⟨β, I, fun i => ω i / L, fun i => √β * γ (ω i) / ω i⟩

def Orbit.readAt (p : Orbit ι) (χ : ℝ) : Orbit ι :=
  ⟨p.duration / χ, fun t => p.coeff (χ*t), p.active, p.low, p.low_active,
    fun i t => p.v i (χ*t)⟩

theorem Orbit.period_readAt (p : Orbit ι) (hχ : 0 < χ) :
    (p.readAt χ).period = p.period.readAt χ :=
  (Period.readAt_physical p.coeff p.duration hχ).symm

theorem Orbit.period_time (p : Orbit ι) (L χ : ℝ) :
    (p.readAt χ).duration / L = p.duration / (L * χ) := by
  change p.duration / χ / L = _
  simp only [div_eq_mul_inv, mul_inv]; ring

theorem physical_d (β : ℝ) (I : Finset ι) (γ : ℝ → ℝ) {i : ι} (hi : 0 < ω i) :
    (physical β L I ω γ).d i = √β * γ (ω i) / L := by
  change ω i / L * (√β * γ (ω i) / ω i) = _
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hi.ne']

theorem physical_exponent (β T : ℝ) (I : Finset ι) (γ : ℝ → ℝ) {i : ι} (hi : 0 < ω i) :
    (physical β L I ω γ).d i * T = √β * γ (ω i) * (T/L) := by
  rw [physical_d β I γ hi, div_mul_eq_mul_div, mul_div_assoc]

theorem physical_stage (a R β : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ)
    (I : Finset ι) (γ : ℝ → ℝ) {i : ι} (hi : 0 < ω i) {j s : ℕ}
    (hj : nodeGen S H p s = j) :
    (physical β (freq R a j) I ω γ).d i = Stage.damping a R β (γ (ω i)) S H p s := by
  rw [physical_d _ _ _ hi, Stage.damping, hj]

/-- The dimensional time change is independent of the number of modes
and of their velocities. -/
theorem physical_loss (β T : ℝ) (I A : Finset ι) (ω : ι → ℝ) (γ : ℝ → ℝ)
    (hL : 0 < L) (hω : ∀ i ∈ A, 0 < ω i) (v : ι → ℝ → ℝ) :
    loss A (physical β L I ω γ).d v 0 T =
      loss A (fun i => √β * γ (ω i)) (fun i t => v i (L*t)) 0 (T/L) := by
  let g := rate A (fun i => √β * γ (ω i)) v
  have he : rate A (physical β L I ω γ).d v = fun t => L⁻¹ * g t := by
    funext t
    unfold g rate
    rw [mul_left_comm (L⁻¹)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [physical_d _ _ _ (hω i hi), div_eq_inv_mul, mul_assoc]
  change (∫ t in (0:ℝ)..T, rate A _ _ t) = (∫ t in (0:ℝ)..T/L, g (L*t))
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g hL.ne', mul_zero, mul_div_cancel₀ _ hL.ne',
    smul_eq_mul]

end Kirchhoff.Unified.Forecast
