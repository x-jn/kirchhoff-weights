module

public import Unified.PacketInverseForecast
public import Unified.ForecastOmitted
public import Unified.ForecastCenterBounds

@[expose] public section

/-!
# Comparison for the last edge on the actual spectral trial box

At the shared node the retained value belongs to both pieces.
Thereafter the model evolves by the restricted packet trajectory.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade Cascade.Directions Damping.Arcs MeasureTheory
open Damping.Waits (incoming middle_succ edgeSteps)
open Weights.Cluster (Band Param Packets)
open Forecast (Orbit Parameter sizes)
open Forecast.Packet (Frame Prediction Scale trajectory leg retainedPoint)
open Finset

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {H B C : ℝ} {L : ℕ → support (M+1) → ℝ}
    {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {stop : X → ℕ → Packets D r → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {a R β J N U T α μ : ℝ} {V : ℕ → ℝ}
    {σ₀ : Label → Param} {r₀ : Label → ℝ} {b : Scale σ₀ r₀}
    {P Q : Parameter → Orbit Label} {s : Forecast.Packet.State σ₀ r₀}
    {E δ V₀ η : ℝ} {q : Passive.Constants} {Z : c.SideValues} {flight : ℕ}

local notation "model" => trajectory b P Q s (c.out M)
local notation "period" => leg b P Q s (c.out M)
local notation "δ₀" => Stage.envelope q.envelopeA q.envelopeB μ flight (c.trialWeight a R α V K)

theorem Trials.new_comparisons (h : g.Trials f stop L H B C)
    (hcentre : ∀ x, g.Centre β γ ω (f x) (stop x) a R)
    (hw : Schedule a R V c.short c.long)
    (hh : Damping.Arcs.ceiling H ≤ N) (ht : g.T ≤ N)
    (hT : N ≤ T) (hU : factor N N ≤ U) (hZ : 2 * Passive.price U T * J ≤ q.L)
    (hfreq : ∀ i : Label, Passive.Test a R β (γ (ω i)) (ω i) J i.1)
    (hd : ∀ i, 0 ≤ γ (ω i)) (hq : 1 ≤ q.P)
    (ha : Allowed c.short c.long W c.out) (hb : Frame b a R β K M ω γ)
    (hpred : Prediction b P Q s (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) (β,E) N δ V₀ η (sizes α c.short))
    (hreg : ∀ u ≤ c.out M+1+incoming c.short c.long (M+1), (period u).Regular N)
    (hz : ∀ i : c.Slot, i.future = true → (c.slotLabel i).1+K+3 ≤ M/4 →
      ∀ v : i.Local c.N, c.center M ≤ i.index v →
        Z i v = retainedPoint b (model (i.index v - c.center M)) (c.slotLabel i))
    (hfield : ∀ x, ∀ j ∈ Ico (c.center M) c.N,
      let w := period (j-c.center M)
      |g.phaseTime (f x) (stop x) j - w.duration| ≤ δ₀ j ∧
        ∀ u, u ∈ Set.Icc 0 (g.phaseTime (f x) (stop x) j) → u ∈ Set.Icc 0 w.duration →
          |g.phaseField (f x) (stop x) j u - w.coeff u| ≤ δ₀ j)
    (x : X) (i : c.Slot) (hi : i.future = true) (ho : (c.slotLabel i).1+K+3 ≤ M/4) :
    Passive.NewComparison q a R α μ V c.short c.long c.out K M (c.slotLabel i).1 c.N
      (g.external a R β γ ω (f x) (stop x) (c.slotLabel i))
      (g.exponent (f x) (stop x) i) (i.model (Z i)) := by
  have hold : c.slotLabel i ∈ b.old := by rw [hb.old]; exact Forecast.mem_old.mpr ho
  have htime := (Forecast.Start.old_anchor c i ho).2
  have hn := mem_Icc.mpr (ha M)
  have hsize (j : ℕ) (hj : j ≤ c.N) :
      j-c.center M ≤ c.out M+1+incoming c.short c.long (M+1) := by
    change j ≤ Damping.Waits.middle c.short c.long c.out (M+1) at hj
    rw [middle_succ,edgeSteps] at hj
    unfold center
    omega
  have hread (j : ℕ) (hj : c.center M ≤ j) (hj' : j ≤ c.N) :
      i.model (Z i) j = asPair.symm (retainedPoint b (model (j-c.center M)) (c.slotLabel i)) := by
    obtain ⟨v,rfl⟩ := i.index_surjective hj' (by rw [ite_eq_left hi]; exact htime.le.trans hj)
    rw [Passive.Slot.model,i.localTime_index,hz i hi ho v hj]
  refine ⟨fun j => observed a R β ω γ M (c.slotLabel i)
    (period (j-c.center M)).coeff (period (j-c.center M)).duration, flight,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    change c.center M ≤ j at hj₁
    rw [hread _ (Nat.le_succ_of_le hj₁) hj₂,hread _ hj₁ hj₂.le,
      show j+1-c.center M = j-c.center M+1 by omega]
    exact hb.retained_step hold (hfreq _).positive (hreg _ (hsize j hj₂.le))
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    rw [hread _ hj₁ hj₂.le]
    exact (hpred.retained_size hn (hsize j hj₂.le) hold).trans
      (le_mul_of_one_le_left (pow_nonneg (cutoff_pos ..).le _) hq)
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    obtain ⟨htime',hfield'⟩ := hfield x j hj
    exact h.discrepancy x (hcentre x) hw hh ht hT hU hZ i (hfreq _) (hd _) hj₁ hj₂
      (hreg _ (hsize j hj₂.le)) htime' hfield'

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
