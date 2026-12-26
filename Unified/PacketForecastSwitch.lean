module

public import Unified.PacketForecastModel
public import Unified.StagePeriodicSwitch

@[expose] public section

/-! # Recovering the physical mark from a packet recurrence -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Finset
open Forecast (Parameter Orbit State)
open Loss (modelGap)

variable {σ : Type} {p M K s : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R β μ : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {F : ℕ → Parameter → Orbit Label} {X : Label → Weights.Cluster.Param} {r : Label → ℝ}
    {b : Forecast.Packet.Scale X r} {t : Forecast.Packet.State X r}
    {α E B D L η : ℝ} {U : ℕ → ℝ} {Q : Set Parameter} {W : ℕ}


local notation "P₀" => Forecast.inClock a M M (F M)
local notation "P₁" => Forecast.inClock a M (M+1) (F (M+1))
local notation "param₀" => Forecast.Packet.params b P₀ P₁ t (c.out M) (s-c.center M)

omit [NeZero p] in
theorem packet_switch
    (hs : s ∈ Ico (c.center M) c.N)
    (h : Loss.modelGap μ (c.center M + c.out M) s < 1) :
    Forecast.Packet.leg b P₀ P₁ t (c.out M) (s-c.center M) =
      Forecast.inClock a M (c.mark s) (F (c.mark s)) param₀ := by
  have hne := (return_mark hs h).1
  obtain ⟨hs,ht⟩ := mem_Ico.mp hs
  rw [Forecast.Packet.leg,Forecast.mark,mark,c.owner_eq hs ht]
  by_cases hf : s ≤ c.center M + c.out M
  · rw [ite_eq_left hf,ite_eq_left (show s-c.center M < c.out M by omega)]
  · rw [ite_eq_right hf,ite_eq_right (show ¬ s-c.center M < c.out M by omega)]


open Damping.Waits (incoming)

omit [NeZero p] in
theorem packet_relative (c : Clock σ p (M+1)) (hs : s ≤ c.N) :
    s-c.center M ≤ c.out M+1+incoming c.short c.long (M+1) := by
  rw [N,center,Damping.Waits.middle_succ,Damping.Waits.edgeSteps] at hs
  unfold center
  omega

omit [NeZero p] in
theorem packet_near
    (h : Forecast.Packet.Model a R α β E B D L η U c.short c.long K W M b Q
      (F M) (F (M+1)) t)
    (ha : Allowed c.short c.long W c.out) (hs : s ≤ c.N) :
    param₀ ∈ Metric.closedBall (β,E) η := by
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact h.paths.near _ (mem_Icc.mpr (ha M)) _ (c.packet_relative hs)

end Kirchhoff.Unified.Stage.Restore.Clock
