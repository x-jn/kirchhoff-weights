module

public import Unified.PacketForecastModel

@[expose] public section

/-!
# Forecasts from the actual old terminal slice

The initial packet is the zero extension of the retained part.
The empty first stage has no old-label hypotheses.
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


theorem Conditions.predict_initial
    (hc : Conditions a R α β B L D Z (J*X) G η W U S H)
    (hb : Frame b a R β K M ω γ)
    (h : EdgeBox a R β B L C U S H ω γ M)
    (hd : ∀ i ∈ oldLabels K M, ∀ᵐ q ∂b.ν i, 0 ≤ q.val.2)
    (ha : a ≤ J) (hD : J^2 ≤ D) (hX : 0 ≤ X)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hQ : ∀ x, ‖x-(β,E)‖ ≤ η → x ∈ Q)
    (hp : Marked P Q M J X) (hq : Marked P' Q (M+1) J X)
    {I : Finset Label} (hI : b.old ⊆ I) {s : Slice σ r I} {E₀ : ℝ}
    (he : |E₀-E| ≤ G * (count W * total a R U H))
    (hz : ∀ i, ∀ hi : i ∈ b.old, length (central s ⟨i,hI hi⟩) ≤ 2*Z*√(ε₀ i)*ε₀ i ^ 3)
    (hh : ∀ i, ∀ hi : i ∈ b.old, ‖oscillation s ⟨i,hI hi⟩‖ ≤ ε₀ i ^ 4) :
    Model a R α β E B D (J*X) η U S H K W M b Q P P' (initial b I s E₀) := by
  have hs := initial_bounds (E := E₀) (ε := ε₀) (x := s) (Z := Z) hI hz hh
  exact hc.predict hb h hd ha hD hX hK hQ hp hq he hs.1 hs.2

open Weights.Cluster (assemble centre Pair)

theorem Conditions.predict_assembled
    (hc : Conditions a R α β B L D Z (J*X) G η W U S H)
    (hb : Frame b a R β K M ω γ)
    (h : EdgeBox a R β B L C U S H ω γ M)
    (hd : ∀ i ∈ oldLabels K M, ∀ᵐ q ∂b.ν i, 0 ≤ q.val.2)
    (ha : a ≤ J) (hD : J^2 ≤ D) (hX : 0 ≤ X)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hQ : ∀ x, ‖x-(β,E)‖ ≤ η → x ∈ Q)
    (hp : Marked P Q M J X) (hq : Marked P' Q (M+1) J X)
    {I : Finset Label} (hI : b.old ⊆ I) {v : I → Pair} {s : Slice σ r I} {E₀ : ℝ}
    (he : |E₀-E| ≤ G * (count W * total a R U H))
    (hz : ∀ i, ∀ hi : i ∈ b.old, length (v ⟨i,hI hi⟩) ≤ 2*Z*√(ε₀ i)*ε₀ i ^ 3)
    (hh : ∀ i, ∀ hi : i ∈ b.old, ‖s ⟨i,hI hi⟩‖ ≤ ε₀ i ^ 4)
    (hzero : ∀ i, ∀ hi : i ∈ b.old, s ⟨i,hI hi⟩ (centre σ r i) = 0) :
    Model a R α β E B D (J*X) η U S H K W M b Q P P'
      (initial b I (assemble v s) E₀) := by
  have hpnt (i) (hi : i ∈ b.old) :
      central (σ := fun j : I => σ j.val) (r := fun j => r j.val)
        (assemble v s) ⟨i,hI hi⟩ = v ⟨i,hI hi⟩ := by
    change v ⟨i,hI hi⟩ + s ⟨i,hI hi⟩ (centre σ r i) = v _
    rw [hzero i hi,add_zero]
  refine hc.predict_initial hb h hd ha hD hX hK hQ hp hq hI he ?_ ?_
  · intro i hi
    rw [hpnt i hi]
    exact hz i hi
  · intro i hi
    rw [oscillation,hpnt i hi,assemble,add_sub_cancel_left]
    exact hh i hi

theorem Conditions.predict_zero
    (hc : Conditions a R α β B L D Z (J*X) G η W U S H)
    (hb : Frame b a R β K 0 ω γ)
    (h : EdgeBox a R β B L C U S H ω γ 0)
    (ha : a ≤ J) (hD : J^2 ≤ D) (hX : 0 ≤ X)
    (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hQ : ∀ x, ‖x-(β,E)‖ ≤ η → x ∈ Q)
    (hp : Marked P Q 0 J X) (hq : Marked P' Q (0+1) J X)
    (hG : 0 ≤ G) :
    Model a R α β E B D (J*X) η U S H K W 0 b Q P P' ⟨0,E⟩ := by
  have ho : b.old = ∅ := hb.old.trans (old_zero K)
  refine hc.predict hb h ?_ ha hD hX hK hQ hp hq ?_ ?_ ?_
  · simp
  · change |E-E| ≤ _
    rw [sub_self,abs_zero]
    exact mul_nonneg hG (mul_nonneg (count_nonneg W) hc.time.total_nonneg)
  · simp [ho]
  · simp [ho]

end Kirchhoff.Unified.Forecast.Packet
