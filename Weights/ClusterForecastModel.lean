module

public import Weights.ClusterForecastTrial
public import Unified.PacketForecastModel

@[expose] public section

/-!
# The parameter estimate for a model with an admissible return count

All stamps on the last edge, including the final mark, are covered by
the same forecast. The bound needs no lower estimate for the waiting
time beyond membership in the prescribed interval.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster Weights.Inverse Real
open Damping.Waits (cutoff)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : Label → Param} {r : Label → ℝ}
    {b : Forecast.Packet.Scale D r}
    {g : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (fun j => b.ν j.val)}
    {H B C J a R α μ E A : ℝ} {U : ℕ → ℝ}
    {Y : c.State} {Z : c.SideValues} {T : Energy c.N}
    {S : ℕ → Forecast.Packet.State D r}
    {L : ℕ → support (M+1) → ℝ}

local notation "e" => Fin.last M
local notation "w" => c.trialWeight a R α U K
local notation "box₀" => c.trial a R α μ A J E U K Y Z T


open Damping.Waits (incoming)
open Forecast.Packet (trajectory params)
open Forecast (inClock)

variable {β D₀ B₀ Z₀ η : ℝ} {Q : Set Forecast.Parameter}
    {P P' : Forecast.Parameter → Forecast.Orbit Label} {W : ℕ}
    {s : Forecast.Packet.State D r}

local notation "n" => c.out M
local notation "left₀" => incoming c.short c.long M
local notation "right₀" => incoming c.short c.long (M+1)
local notation "P₀" => inClock a M M P
local notation "Q₀" => inClock a M (M+1) P'
local notation "path₀" => trajectory b P₀ Q₀ s n

omit [NeZero p] in
theorem forecast_count {j : ℕ} (h : j ≤ c.N) :
    j - c.center M ≤ n+1+right₀ := by
  have he := Damping.Waits.middle_succ c.short c.long c.out M
  change c.N = c.center M + (n+1+right₀) at he
  omega

theorem forecast_ordinal (i : c.Time e) :
    c.stamp e i - c.center M = (i.val + (n:ℤ)).toNat := by
  rw [c.stamp_eq,Fin.val_last,Nat.add_sub_cancel_left]
  rfl

theorem predicted_shift
    {κ : (box₀).box → ℕ → Forecast.Packet.Slice D r (support (M+1)) → ℝ}
    (q : g.Trials (fun t : (box₀).box => t.val) κ L H B C)
    (t : (box₀).box) (i : c.Time e)
    (hs : Ready a R α U c.short c.long K) (hα : α ≤ R)
    (htot : total a R U c.long ≤ 1/2) (hr : ∀ j, r j = Damping.Waits.freq R a j.1)
    (hb : g.β = β)
    (h : Forecast.Packet.Model a R α β E B₀ D₀ Z₀ η U c.short c.long K W M b Q P P' s)
    (hn : n ∈ Finset.Icc left₀ (left₀+W))
    (ht : (∑ j : support (M+1), tolerance (r j.val)) ≤ 1)
    (hE : c.energyAt t.val (c.stamp e i) ≤ H)
    (hm : energyFactor g.β H * (∑ j : support (M+1), tolerance (r j.val)) ≤
      c.margin g.β t.val (c.stamp e i))
    (hZ : ∀ d : c.Slot, ∀ u : d.Local c.N, c.center M ≤ d.index u →
      Z d u = Forecast.Packet.retainedPoint b (path₀ (d.index u - c.center M)) (c.slotLabel d))
    (hT : ∀ v : Fin (c.N+1), c.center M ≤ v.val →
      T v = (path₀ (v.val-c.center M)).energy)
    (hf : Forecast.Packet.shiftCost b.β (2 * H) *
      (∑ j : support (M+1), cutoff α c.short j.val.1) ≤ 1)
    (hh : Forecast.Packet.newMass b (support (M+1)) (path₀ (c.stamp e i-c.center M))
      (g.error t.val (κ t) (c.stamp e i)) ≤ w (c.stamp e i)) :
    dist (params b P₀ Q₀ s n (c.stamp e i-c.center M)) (g.sourceParams t.val (κ t) e i) ≤
      w (c.stamp e i) * (energyCap a A μ + 1) := by
  refine q.trial_shift t i hs hα htot hr (hb.trans h.beta.symm) h.old ht hE hm hZ hT ?_ hf hh
  intro j hj
  refine (h.prediction.sup hn (forecast_count (c.stamp_le e i)) hj).trans ?_
  exact pow_le_of_le_one (cutoff_pos α c.short j.1).le
    (cutoff_le_one hs.toSchedule hs.alpha _) (by decide : 3 ≠ 0)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
