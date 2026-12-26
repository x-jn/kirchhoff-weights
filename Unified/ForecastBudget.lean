module

public import Unified.ForecastBounds
public import Unified.ForecastOmitted

@[expose] public section

/-!
# Common variation allowance

The maximal outgoing count is used to estimate all candidates at
once. Thus no choice of the added wait is involved in this estimate.
The energy bound is that of the stage ending at the shared middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Stage Damping.Waits Filter Cascade
open scoped Topology

variable {a R D L α η : ℝ} {U S H : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

def budget (β D : ℝ) (W : ℕ) (a R : ℝ) (U H : ℕ → ℝ) :=
  (drift β D * (5 + (W:ℝ))) * total a R U H

theorem budget_nonneg (h : Schedule a R U S H) (hD : 0 ≤ D) (β : ℝ) (W : ℕ) :
    0 ≤ budget β D W a R U H :=
  mul_nonneg (mul_nonneg (drift_nonneg β hD) (by positivity)) h.total_nonneg

theorem steps_cost (h : Schedule a R U S H) (hD : 0 ≤ D) (β : ℝ) (W M : ℕ) :
    ((incoming S H M+W+1+incoming S H (M+1):ℕ):ℝ) *
      (drift β D * err U R a (M/4)) ≤ budget β D W a R U H := by
  let p := fun m => incoming S H m + W
  have hp : Allowed S H W p := fun _ => ⟨Nat.le_add_right _ _,le_rfl⟩
  have hd := drift_nonneg β hD
  refine (mul_le_mul_of_nonneg_right (h.edge_bound hp M).2
    (mul_nonneg hd (h.errpos (M/4)).le)).trans ?_
  rw [budget]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.term_le (M/4)) (by positivity))
  exact le_of_eq (by ring)

theorem budget_small (h : Family a 𝒰 𝒮 ℋ) (β D L : ℝ) (W : ℕ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, budget β D W a R (𝒰 R) (ℋ R) ≤ η ∧
      L * budget β D W a R (𝒰 R) (ℋ R) ≤ 1 := by
  have hv : Tendsto (fun R => budget β D W a R (𝒰 R) (ℋ R)) atTop (𝓝 0) := by
    simpa only [mul_zero,budget] using h.total_tendsto.const_mul (drift β D * (5 + (W:ℝ)))
  have hl := hv.const_mul L
  rw [mul_zero] at hl
  exact (hv.eventually_le_const hη).and (hl.eventually_le_const zero_lt_one)

theorem initial_small (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α)
    (β E D F : ℝ) (W : ℕ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ (K M : ℕ) (t : State Label),
      (∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α (𝒮 R) i) →
      |t.energy-E| ≤ F * (count W * total a R (𝒰 R) (ℋ R)) →
      ‖parameter (oldLabels K M) β (retain (oldLabels K M) t) - (β,E)‖ +
        budget β D W a R (𝒰 R) (ℋ R) ≤ η := by
  have hlim := (h.total_tendsto.const_mul (count W)).const_mul F
  rw [mul_zero,mul_zero] at hlim
  have hη' : 0 < η/3 := by positivity
  filter_upwards [family_initial h hα β E hη',hlim.eventually_le_const hη',
    budget_small h β D 1 W hη'] with R hi he hv
  intro K M t ht hE
  have hp := hi (oldLabels K M) t (fun i h' => ht i (old_passive K M h'))
  exact (add_le_add (hp.trans (add_le_add (hE.trans he) le_rfl)) hv.1).trans_eq (by ring)

end Kirchhoff.Unified.Forecast
