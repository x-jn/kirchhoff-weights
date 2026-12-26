module

public import Unified.PacketForecastModel

@[expose] public section

/-!
# Quantitative summation of the two clock errors

Off the unique change of mark, elapsed periods and coefficients
on normalized time intervals vary Lipschitz-continuously. The
absolute accumulated drag has the same small budget, uniformly
over the whole closed spectral ball.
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

theorem Model.same_mark
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hj : j < n+1+in₀) (hne : j+1 ≠ n) :
    Period.Close (o₀ (j+1)).period (o₀ j).period (Z*‖p₀ (j+1) - p₀ j‖) := by
  have h₁ := h.region _ (h.paths.near n hn (j+1) hj)
  have h₀ := h.region _ (h.paths.near n hn j hj.le)
  unfold leg mark
  by_cases hjn : j < n
  · rw [ite_eq_left hjn,ite_eq_left (show j+1 < n by omega)]
    exact h.left.move _ h₁ _ h₀
  · rw [ite_eq_right hjn,ite_eq_right (show ¬ j+1 < n by omega)]
    exact h.right.move _ h₁ _ h₀

theorem Model.clock_error
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) :
    ∑ j ∈ range u, (if j+1 = n then 0 else |(o₀ (j+1)).duration - (o₀ j).duration|) ≤
      Z * VI := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.paths.total n hn u hu) h.lipschitz)
  rw [Forecast.variation,mul_sum]
  refine sum_le_sum fun j hj => ?_
  split
  · exact mul_nonneg h.lipschitz (norm_nonneg _)
  · rename_i hne
    exact (h.same_mark hn ((mem_range.mp hj).trans_le hu) hne).1

theorem Model.absolute_drag
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀)
    (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    ∑ j ∈ range u, |drag b q.val * (o₀ j).duration| ≤ VI := by
  have hd := h.data.radius
  have hm := zero_le_one.trans h.data.one
  have he := drift_lower b.β h.data.one
  have hs : u ≤ out₀+W+1+in₀ := by have := (mem_Icc.mp hn).2; omega
  calc
    _ ≤ ∑ _j ∈ range u, D * δ₀ := by
      refine sum_le_sum fun j hj => ?_
      have ht := (h.regular hn ((mem_range.mp hj).le.trans hu)).time
      rw [abs_mul,abs_of_pos (ht.pos h.data.one),mul_comm D]
      exact mul_le_mul (h.data.oldDrag i hi q) ht.2 (ht.pos h.data.one).le hd
    _ = (u:ℝ)*(D*δ₀) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ VI := (mul_le_mul (Nat.cast_le.mpr hs)
      (mul_le_mul_of_nonneg_right he hd) (mul_nonneg hm hd) (Nat.cast_nonneg _)).trans h.allowance

theorem clock_error_tendsto {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (β D Z : ℝ) (W : ℕ) :
    Tendsto (fun R => Z * budget β D W a R (𝒰 R) (ℋ R)) atTop (𝓝 0) := by
  have hv := (h.total_tendsto.const_mul (drift β D * (5 + (W:ℝ)))).const_mul Z
  simpa only [budget,mul_zero] using hv

end Kirchhoff.Unified.Forecast.Packet
