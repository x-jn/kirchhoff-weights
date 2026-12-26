module

public import Unified.ForecastRead
public import Unified.ForecastLabels

@[expose] public section

/-!
# Omitted labels in the new reading

Uniformity is over every finite set of labels, including the empty
initial stage. The threshold is taken only after the wait family has
been fixed. The constant for the change of reading gains the full
factor δ, not just an absolute smallness bound.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Stage Finset Filter Damping.Waits

variable {a α β E η R : ℝ} {U S H : ℕ → ℝ} {K M : ℕ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {J : Finset Label} {t : State Label}

def sizes (α : ℝ) (S : ℕ → ℝ) (i : Label) : ℝ := cutoff α S i.1

theorem mass_le_moment (a R : ℝ) (ht : ∀ i ∈ J, ‖t.z i‖ ≤ sizes α S i) :
    ∑ i ∈ J, ‖t.z i‖ ^ 2 ≤ ∑ i ∈ J, moment a R α S 0 2 i.1 := by
  refine sum_le_sum fun i hi => ?_
  rw [moment, pow_zero, one_mul,Real.rpow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht i hi) 2

theorem omitted_mass (h : Schedule a R U S H) (hα : 0 < α)
    (ht : ∀ i ∈ J, ‖t.z i‖ ≤ sizes α S i) (K M : ℕ) :
    ∑ i ∈ J \ oldLabels K M, ‖t.z i‖ ^ 2 ≤
      delta α S K M * ∑ i ∈ J \ oldLabels K M, moment a R α S 0 (7/4) i.1 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have he := cutoff_pos α S i.1
  refine (pow_le_pow_left₀ (norm_nonneg _) (ht i (mem_sdiff.mp hi).1) 2).trans ?_
  rw [sizes, ← Real.rpow_two, show (2:ℝ) = 1/4+7/4 by norm_num,
    Real.rpow_add he, moment,pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (h.recent hα (omitted_recent hi)) (Real.rpow_nonneg he.le _)

theorem family_initial (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (β E : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ (J : Finset Label) (t : State Label),
      (∀ i ∈ J, ‖t.z i‖ ≤ sizes α (𝒮 R) i) →
      ‖parameter J β (retain J t) - (β,E)‖ ≤ |t.energy - E| + η := by
  filter_upwards [family_sum h hα 0 (show (0:ℝ) < 2 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) zero_lt_one,
    family_sum h hα 0 (show (0:ℝ) < 2 by norm_num)
      (show 0 ≤ 3+|β| by positivity) hη] with R hm hs
  intro J t ht
  rw [retain_parameter]
  exact (parameter_initial β E (mass_le_moment a R ht)
    (by simpa only [one_mul] using hm J)).trans (add_le_add le_rfl (hs J))

theorem family_jump (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (β : ℝ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ (K M : ℕ) (t : State Label),
      (∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α (𝒮 R) i) →
      ‖parameter (oldLabels K M) β (retain (oldLabels K M) t) -
        parameter (incomingPassive M) β t‖ ≤ η * delta α (𝒮 R) K M := by
  filter_upwards [h.schedules, family_sum h hα 0 (show (0:ℝ) < 2 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) zero_lt_one,
    family_sum h hα 0 (show (0:ℝ) < 7/4 by norm_num)
      (show 0 ≤ 3+|β| by positivity) hη] with R hr hm hs
  intro K M t ht
  have hc := (mass_le_moment a R ht).trans (show _ ≤ 1 by
    simpa only [one_mul] using hm (incomingPassive M))
  refine (at_middle β (old_passive K M) hc (omitted_mass hr hα ht K M)).trans ?_
  rw [mul_left_comm, mul_comm η]
  exact mul_le_mul_of_nonneg_left (hs _) (delta_pos ..).le

end Kirchhoff.Unified.Forecast
