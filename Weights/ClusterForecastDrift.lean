module

public import Weights.ClusterTrim
public import Weights.ClusterForecastSide
public import Weights.ClusterForecastBudget
public import Unified.PacketSampleArc

@[expose] public section

/-!
# Drift of the moving stiffness reading on the last edge

The physical frequency bound is independent of the Gaussian
propagation constant used to control the history.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Waits (cutoff freq)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support (M+1) → ℝ}
    {a R α β H B C F G : ℝ} {U : ℕ → ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}

local notation "e" => Fin.last M
local notation "I" => support (M+1)

theorem last_drift (q : g.Trials z k L H B C)
    (x : X) {i j : c.Time e} (hj : j.val = i.val+1)
    (hz : c.Matches (z x)) (hs : c.Small α (z x))
    (hw : Ready a R α U c.short c.long K)
    (h : Forecast.EdgeBox a R β F G H U c.short c.long ω γ M)
    (hα : α ≤ R)
    (hD : ∀ l : I, D l = spectralParam β γ (ω l.val))
    (hr : ∀ l : I, r l = Damping.Waits.freq R a l.val.1)
    (hu : g.ρ (c.stamp e i) ≤ 1)
    (hm : ∑ l : I, r l * cutoff α c.short l.val.1 ≤ 1) :
    let s := c.stamp e i
    ∀ t ∈ Icc 0 g.T, |(reading ν (retained (M+1) (activeAt M)) g.β
        (g.arc (z x) (k x) s t)).1 - (g.sourceParams (z x) (k x) e i).1| ≤
      driftPrice (Damping.Arcs.ceiling H) g.T F * g.ρ s := by
  have hi : c.stamp e i < c.N := c.stamp_lt hj
  have hρ := ((q.scale x).unit _ hi).le
  intro s t ht
  rw [g.sourceParams_eq]
  refine q.sampled_drift x (A := packetActive e) (ε := fun l => cutoff α c.short l.val.1)
    hi ?_ (zero_le_one.trans h.box) hρ hu ?_ ?_ ?_ ?_
    (fun l => cutoff_le_one hw.toSchedule hw.alpha _) hm ht
  · intro l
    rw [hD]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (h.sign _ l.property)) hρ
  · intro l
    rw [hr]
    exact h.unit _
  · intro l
    rw [hD,hr]
    exact (abs_of_pos (h.pos _ l.property)).trans_le (h.hi _ l.property)
  · intro l hl
    exact g.passive_small (k x) hz hs _ _ (j := l) (mt mem_packetActive.mpr hl)
  intro l
  rw [hr]
  exact (Forecast.Packet.tolerance_square hw hα _).trans
    (pow_le_of_le_one (cutoff_pos α c.short _).le
      (cutoff_le_one hw.toSchedule hw.alpha _) (by decide : 2 ≠ 0))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
