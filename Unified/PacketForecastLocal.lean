module

public import Unified.PacketForecastModel

@[expose] public section

/-!
# Local bounds on a single proposed edge

These estimates retain the factor H(j+1) err(j) before bounding it
by the global schedule total. They hold for every proposal and every
initial part of it.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade (Label activeAt)
open Stage MeasureTheory Finset
open Weights.Cluster (Param Band spectralParam)
open Damping.Waits (freq_pos freq_mono freq_add err cutoff old_ratio_small)
open Damping.Transfer (slowThreshold slowThreshold_pos slow_of_threshold)

local notation "λ₀" => Damping.Waits.freq

variable {a R β B L C D α : ℝ} {U S H : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {K M : ℕ} {i : Label}
    {r : Label → ℝ} {σ : Label → Param}


open Damping.Waits (incoming)
open Weights.Cluster (oscillation central)
open Weights.Old (length)

variable {E Z J G η X : ℝ} {W : ℕ} {b : Scale σ r}
    {Q : Set Parameter} {P P' : Parameter → Orbit Label} {t : State σ r}

local notation "VI" => budget β D W a R U H
local notation "out₀" => incoming S H M
local notation "in₀" => incoming S H (M+1)
local notation "A" => inClock a M M P
local notation "A'" => inClock a M (M+1) P'
local notation "δ₀" => err U R a (M/4)
local notation "ε₀" => sizes α S


open Weights.Old (Period)
open Filter
open scoped Topology

variable {n u j : ℕ}

local notation "o₀" => leg b A A' t n
local notation "p₀" => params b A A' t n


private theorem weighted_count (hs : Schedule a R U S H)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) {F : ℝ} (hf : 0 ≤ F) :
    (u:ℝ) * (F*δ₀) ≤ (F * (5 + (W:ℝ))) * (H (M/4+1)*δ₀) := by
  let m := fun k => incoming S H k + W
  have hm : Allowed S H W m := fun _ => ⟨Nat.le_add_right _ _,le_rfl⟩
  have hc : u ≤ Damping.Waits.edgeSteps S H m M := by
    change u ≤ out₀+W+1+in₀
    have := (mem_Icc.mp hn).2
    omega
  have hk := (Nat.cast_le.mpr hc).trans (hs.edge_bound hm M).2
  refine (mul_le_mul_of_nonneg_right hk (mul_nonneg hf (hs.errpos _).le)).trans_eq ?_
  ring

theorem Model.local_variation
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hs : Schedule a R U S H)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) :
    Forecast.variation p₀ u ≤ (drift β D * (5 + (W:ℝ))) * (H (M/4+1)*δ₀) :=
  (variation_le (fun k hk => h.paths.step n hn k (hk.trans_le hu))).trans
    (weighted_count hs hn hu (drift_nonneg β (zero_le_one.trans h.data.one)))

theorem Model.local_charge
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hs : Schedule a R U S H)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) :
    t.energy - (trajectory b A A' t n u).energy =
      ∑ j ∈ range u, forecastLoss b A A' t n j ∧
    0 ≤ t.energy - (trajectory b A A' t n u).energy ∧
    t.energy - (trajectory b A A' t n u).energy ≤
      (lossCap D * (5 + (W:ℝ))) * (H (M/4+1)*δ₀) := by
  have he (k : ℕ) : t.energy - (trajectory b A A' t n k).energy =
      ∑ j ∈ range k, forecastLoss b A A' t n j := by
    induction k with
    | zero => rw [trajectory_zero,sub_self,sum_range_zero]
    | succ k ih => rw [energy_step,sum_range_succ,← ih]; ring
  rw [he u]
  refine ⟨rfl,sum_nonneg fun j hj => (h.prediction.cost n hn j
    ((mem_range.mp hj).trans_le hu)).1,?_⟩
  refine le_trans ?_ (weighted_count hs hn hu (lossCap_nonneg (zero_le_one.trans h.data.one)))
  refine (sum_le_sum (s := range u) (g := fun _ => lossCap D * δ₀) fun j hj =>
    (h.prediction.cost n hn j ((mem_range.mp hj).trans_le hu)).2).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

end Kirchhoff.Unified.Forecast.Packet
