module

public import Unified.PacketLossFrequency
public import Unified.PacketForecastConclusions
public import Unified.TrialBridge

@[expose] public section

/-!
# Reading the full forecast along the new edge
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label activeAt supportAt)
open Weights.Cluster (Param)
open Forecast (Orbit Parameter inClock)
open Forecast.Packet (Scale State Slice newMass retainedPoint trajectory leg forecastLoss)
open Damping.Waits (cutoff incoming edgeSteps middle_succ err)
open Finset Restore

variable {p K M W : ℕ} [NeZero p] {τ : Type} {c : Clock τ p (M+1)}
    {a R α μ E β F L H B C B₀ Z A J η G D X : ℝ} {U : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {σ : Label → Param}
    {b : Scale σ (scales a R)} {v : State σ (scales a R)}
    {Q : Set Parameter} {P P' : Parameter → Orbit Label} {κ : Loss.Compact}

local notation "e" => Fin.last M
local notation "p₀" => inClock a M M P
local notation "p₁" => inClock a M (M+1) P'
local notation "S₀" => trajectory b p₀ p₁ v (c.out M)
local notation "o₀" => leg b p₀ p₁ v (c.out M)

theorem last_time {s : ℕ} (hs : s ∈ Ico (c.center M) c.N) :
    ∃ i : c.Time e, c.stamp e i = s := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
  obtain ⟨j,i,k,hi,hk⟩ := c.locate h₂
  have he : j = e := by
    apply Fin.ext
    have ho := c.owner_eq (c.stamp_mem j i).1 (c.stamp_lt hk)
    rw [hi] at ho
    exact ho.symm.trans (c.owner_eq h₁ h₂)
  subst j
  exact ⟨i,hi⟩

omit [NeZero p] in
theorem index_le {s : ℕ} (hs : s ≤ c.N) :
    s - c.center M ≤ c.out M + 1 + incoming c.short c.long (M+1) := by
  unfold Clock.N Clock.center at hs
  rw [middle_succ,edgeSteps] at hs
  unfold Clock.center
  omega

variable {s : ℕ}

omit [NeZero p] in
theorem forecast_data
    (h : Forecast.Packet.Model a R α β E F D Z η U c.short c.long K W M b Q P P' v)
    (hn : c.out M ∈ Icc (incoming c.short c.long M) (incoming c.short c.long M+W))
    (hP : Forecast.Marked P Q M G X) (hP' : Forecast.Marked P' Q (M+1) G X)
    (hs : s ≤ c.N) :
    (o₀ (s-c.center M)).Regular D ∧ (o₀ (s-c.center M)).active ⊆ activeAt M ∧
    ∀ j ∈ b.old, ‖(S₀ (s-c.center M)).z j‖ ≤ cutoff α c.short j.1 := by
  have hu := index_le hs
  refine ⟨h.regular hn hu,?_,?_⟩
  · have hq := h.region _ (h.paths.near _ hn _ hu)
    rw [leg,Forecast.mark]
    split
    · change (P _).active ⊆ activeAt M
      rw [hP.support _ hq]
      exact subset_union_left
    change (P' _).active ⊆ activeAt M
    rw [hP'.support _ hq]
    exact subset_union_right
  intro j hj
  have hcut := h.data.cutoff j hj
  rw [h.old] at hj
  refine (h.sup hn hu hj).trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_left (cutoff_pos ..).le
    (pow_le_one₀ (cutoff_pos ..).le hcut)

end Kirchhoff.Unified.Stage.PacketLoss
