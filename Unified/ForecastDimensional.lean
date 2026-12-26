module

public import Unified.ForecastClock
public import Unified.ForecastVelocity

@[expose] public section

/-!
# Recovering dimensional time

A linear change of time is performed on both passive equations,
including their endpoint derivatives, and separately on both parts
of the loss. The low active velocity belongs to the first integral.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs Set

variable {ι : Type*} {p : Orbit ι} {s : State ι} {I : Finset ι}
    {β L D r : ℝ} {ω : ι → ℝ} {γ : ℝ → ℝ} {i : ι} {ε : ι → ℝ}

theorem unscale {T L ρ d : ℝ} {c x v : ℝ → ℝ} (hL : 0 < L)
    (h : Damped T (ρ/L) (d/L) c x v) :
    Damped (T/L) ρ d (fun t => c (L*t)) (fun t => x (L*t)) (fun t => v (L*t)) := by
  intro t ht
  have hm := maps_period hL T
  obtain ⟨hx,hv⟩ := h _ (hm ht)
  have hh := ((hasDerivAt_id' t).const_mul L).hasDerivWithinAt (s := Icc 0 (T/L))
  constructor
  · exact (hx.comp t hh hm).congr_deriv (by field_simp)
  · exact (hv.comp t hh hm).congr_deriv (by field_simp)

theorem physical_solution (hp : Continuous p.coeff) (hL : 0 < L) (hi : 0 < ω i)
    (β : ℝ) (γ : ℝ → ℝ) (I : Finset ι) (s : State ι) :
    let b := physical β L I ω γ
    Damped (p.duration/L) (ω i) (√β * γ (ω i)) (fun t => p.coeff (L*t))
      (fun t => (trace b p s i (L*t)).1) (fun t => passiveV b p s i (L*t)) := by
  have h := trace_solves hp (physical β L I ω γ) s i
  rw [physical_d _ _ _ hi] at h
  exact unscale hL h

theorem charge_dimensional (h : Data (physical β L I ω γ) D r ε)
    (hp : p.Regular D) (hL : 0 < L)
    (hω : ∀ i ∈ p.active, 0 < ω i) (ho : ∀ i ∈ I, 0 < ω i)
    (ha : ∀ i ∈ p.active, 0 ≤ (physical β L I ω γ).d i ∧ (physical β L I ω γ).d i ≤ r)
    (hs : ∀ i ∈ I, ‖s.z i‖ ≤ ε i ^ 2) :
    let b := physical β L I ω γ
    let d := fun i => √β * γ (ω i)
    charge b p s = loss p.active d (fun i t => p.v i (L*t)) 0 (p.duration/L) +
      loss I d (fun i t => passiveV b p s i (L*t)) 0 (p.duration/L) := by
  obtain ⟨_,_,_,he,_⟩ := charge_bounds h hp ha (s := s) hs
  intro b d
  rw [he,activeLoss,physical_loss β _ I _ ω γ hL hω,
    show (physical β L I ω γ).old = I from rfl,physical_loss β _ I I ω γ hL ho]

@[simp] theorem undamped_charge (β L : ℝ) (I : Finset ι) (ω : ι → ℝ)
    (p : Orbit ι) (s : State ι) :
    charge (physical β L I ω (fun _ => 0)) p s = 0 := by
  simp [charge,rate,Scale.d,physical]

@[simp] theorem undamped_energy (β L : ℝ) (I : Finset ι) (ω : ι → ℝ)
    (P Q : Parameter → Orbit ι) (s : State ι) (n u : ℕ) :
    (trajectory (physical β L I ω (fun _ => 0)) P Q s n u).energy = s.energy := by
  induction u with
  | zero => rw [trajectory_zero]
  | succ u ih => rw [energy_step,forecastLoss,undamped_charge,sub_zero,ih]

end Kirchhoff.Unified.Forecast
