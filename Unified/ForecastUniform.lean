module

public import Unified.ForecastBudget
public import Unified.ForecastScale
public import Unified.ForecastTail

@[expose] public section

/-!
# Uniform conditions before extending a stage

The order of choices is fixed. The wait family, elliptic bounds,
regularity constants and requested accuracy are given first. The
threshold in R is independent of M, of the particular cut, of the
modal window within the allowed frequency box and of the old orbit.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Stage Damping.Waits Filter
open Weights.Old (length)
open Damping.Transfer (slowThreshold)

structure Conditions (a R α β E B F D L G Z η : ℝ) (W : ℕ) (U S H : ℕ → ℝ) : Prop where
  time : Schedule a R U S H
  large : Real.exp 1 ≤ D
  variation : budget β D W a R U H ≤ η
  product : L * budget β D W a R U H ≤ 1
  initial : ∀ (K M : ℕ) (t : State Label),
    (∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α S i) →
    |t.energy-E| ≤ G * (count W * total a R U H) →
    ‖parameter (oldLabels K M) β (retain (oldLabels K M) t) - (β,E)‖ +
      budget β D W a R U H ≤ η
  jump : ∀ (K M : ℕ) (t : State Label),
    (∀ i ∈ incomingPassive M, ‖t.z i‖ ≤ sizes α S i) →
    ‖parameter (oldLabels K M) β (retain (oldLabels K M) t) -
      parameter (incomingPassive M) β t‖ ≤ η * delta α S K M
  size : ∀ l (z : ℝ × ℝ),
    length z ≤ 2 * Z * √(cutoff α S l) * cutoff α S l ^ 3 →
    multiplier D * length z ≤ cutoff α S l ^ 3
  numerical : ∀ (C : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) (K M : ℕ),
    EdgeBox a R β B F C U S H ω γ M → B * a⁻¹ ^ K ≤ slowThreshold D →
    Data (edge a R β ω γ K M) D (err U R a (M/4)) (sizes α S) ∧
      (∑ i ∈ oldLabels K M, (edge a R β ω γ K M).ρ i * sizes α S i ^ 4) ≤
        η * err U R a (M/4)

theorem uniform {a α D B Z η : ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hD : Real.exp 1 ≤ D)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hη : 0 < η) (β E F L G : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, Conditions a R α β E B F D L G Z η W (𝒰 R) (𝒮 R) (ℋ R) := by
  have hd := (Real.exp_pos _).trans_le hD
  have hfour : (0:ℝ) < 4 := by norm_num
  filter_upwards [h.schedules,budget_small h β D L W hη, initial_small h hα β E D G W hη,
    family_jump h hα β hη, family_size h hα hd.le hZ,
    family_sum h hα 0 hfour (show (0:ℝ) ≤ 1 by norm_num) zero_lt_one,
    family_sum h hα 1 hfour hB (lt_min hη zero_lt_one),
    Damping.Transfer.large_scale h hα hd (1/2) F W] with R hr hv hi hj hs hm hm' hu
  refine ⟨hr,hD,hv.1,hv.2,hi,hj,hs,?_⟩
  intro C ω γ K M hb hk
  have ht := hm' (oldLabels K M)
  have h₀ := hm (oldLabels K M)
  rw [one_mul] at h₀
  exact ⟨edge_data hb hD hk hu.2.2 hα h₀ (ht.trans (min_le_right ..)),
    old_motion hb K hη.le (ht.trans (min_le_left ..))⟩

end Kirchhoff.Unified.Forecast
