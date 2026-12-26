module

public import Unified.PacketForecastConclusions

@[expose] public section

/-!
# The actual old pair on an arbitrary subinterval

The transfer is applied pointwise before taking a supremum over
the ball. The same bound controls the whole continuous curve
during each old period in the edge clock.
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


open Weights.Cluster (dampingRatio)
open Weights.Old (Controlled)
open Cascade.Products (segment segment_zero segment_succ)
open Damping.Arcs (rate loss)

variable {n u v : ℕ}


local notation "x₀" => trajectory b A A' t n
local notation "p₀" => leg b A A' t n

theorem Model.history
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) (hv : v ≤ u)
    (hi : i ∈ b.old) (q : Band (σ i) (r i)) :
    ‖(x₀ u).z i q‖ ≤ price D * ‖(x₀ v).z i q‖ ∧
    ‖(x₀ v).z i q‖ ≤ price D * ‖(x₀ u).z i q‖ := by
  let T := fun j => advance (freq b q.val) (dampingRatio q.val)
    (orbitAt (fun x => (A x).period) (fun x => (A' x).period) (params b A A' t n) n j)
  have hseg (k) (hk : v+k ≤ u) :
      (x₀ (v+k)).z i q = segment T v k ((x₀ v).z i q) := by
    induction k with
    | zero => rw [Nat.add_zero,segment_zero]; rfl
    | succ k ih =>
      rw [show v + (k+1) = v+k+1 by omega,segment_succ,
        trajectory_old hi A A' t n (v+k) (h.data.positive i hi q)
          (h.regular hn (by omega)),ih (by omega)]
      rfl
  have he := hseg (u-v) (by omega)
  rw [Nat.add_sub_of_le hv] at he
  rw [he]
  have hc := h.controlled hn hu hv hi q
  exact ⟨hc.forward _,hc.backward _⟩

open Damping.Arcs (factor factor_nonneg)

theorem Model.history_sup
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u ≤ n+1+in₀) (hv : v ≤ u)
    (hi : i ∈ b.old) :
    ‖(x₀ u).z i‖ ≤ price D * ‖(x₀ v).z i‖ ∧
    ‖(x₀ v).z i‖ ≤ price D * ‖(x₀ u).z i‖ := by
  have hp := price_nonneg (zero_le_one.trans h.data.one)
  constructor
  · exact (ContinuousMap.norm_le _ (mul_nonneg hp (norm_nonneg _))).mpr fun q =>
      (h.history hn hu hv hi q).1.trans (mul_le_mul_of_nonneg_left
        (((x₀ v).z i).norm_coe_le_norm q) hp)
  · exact (ContinuousMap.norm_le _ (mul_nonneg hp (norm_nonneg _))).mpr fun q =>
      (h.history hn hu hv hi q).2.trans (mul_le_mul_of_nonneg_left
        (((x₀ u).z i).norm_coe_le_norm q) hp)

theorem Model.during
    (h : Model a R α β E B D Z η U S H K W M b Q P P' t)
    (hn : n ∈ Icc out₀ (out₀+W)) (hu : u < n+1+in₀)
    (hi : i ∈ b.old) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (p₀ u).duration) :
    ‖trace b (p₀ u) (x₀ u) i τ‖ ≤ factor D D * (ε₀ i)^3 := by
  have hc := factor_nonneg (zero_le_one.trans h.data.one) D
  have hm := h.prediction.sup hn hu.le hi
  refine (ContinuousMap.norm_le _ (mul_nonneg hc ((norm_nonneg _).trans hm))).mpr ?_
  exact fun q => (trace_bound h.data (h.regular hn hu.le) (x₀ u) hi q hτ).trans
    (mul_le_mul_of_nonneg_left ((((x₀ u).z i).norm_coe_le_norm q).trans hm) hc)

end Kirchhoff.Unified.Forecast.Packet
