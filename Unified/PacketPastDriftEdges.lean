module

public import Unified.PacketPastDriftWindow
public import Unified.PacketPastDriftTrial
public import Unified.BootstrapEstimate

@[expose] public section

/-!
# Source drift on each edge of a solved packet history
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster
open Damping.Waits (cutoff one_le_freq)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ}
    {H B C A α β a R F G : ℝ} {U : ℕ → ℝ} {K : ℕ}
    {γ : ℝ → ℝ} {ω : Label → ℝ}

theorem source_drift (q : g.Trials f k L H B C) (x : X)
    (ha : (c.packetPath (f x) (k x)).Agreement g.elastic g.damping g.time
      (c.marked g.start) g.θ c.N)
    (hz : c.Matches (f x)) (hs : c.Small α (f x))
    (hr : Ready a R α U c.short c.long K)
    (hf : Damping.Sparse.FrequencyBox a R β F G H ω γ U c.short c.long)
    (hm : Loss.Moments a R α A c.short) (hA : 1 ≤ A) (hα : α ≤ R)
    (hD : ∀ l, D l = spectralParam β γ (ω l.val))
    (hv : ∀ l, r l = Damping.Waits.freq R a l.val.1)
    (hρ : g.ρ = timeUnit a R c.short c.long c.out) :
    Bootstrap.EdgeDrift (g.sourceParams (f x) (k x))
      (Bootstrap.pureWeight c.m a R U c.short c.long c.out)
      (packetDrift (Damping.Arcs.ceiling H) g.T F) := by
  intro e i j hij
  have ht := hf.boxes M e.val
  have h₀ : 0 ≤ g.ρ (c.stamp e i) := by
    rw [hρ]
    exact (timeUnit_pos hr.toSchedule _ _).le
  refine q.reading_step x ha e hij (packetActive_card e) (zero_le_one.trans ht.box)
    ?_ ?_ ?_ ?_ (ε := fun l => cutoff α c.short l.val.1)
    ?_ ?_ (fun _ => cutoff_le_one hr.toSchedule hr.alpha _) ?_ ?_ ?_
  · intro l
    rw [hD]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (ht.sign _ l.property)) h₀
  · rw [hρ,timeUnit]
    exact inv_le_one_of_one_le₀ (one_le_freq hr.scale hr.growth.le _)
  · intro l
    rw [hv]
    exact one_le_freq hr.scale hr.growth.le _
  · intro l
    rw [hD,hv]
    exact (abs_of_pos (ht.pos _ l.property)).trans_le (ht.hi _ l.property)
  · intro l hl
    exact g.passive_small (k x) hz hs e i (j := l) (mt mem_packetActive.mpr hl)
  · intro l
    rw [hv]
    exact Damping.Clusters.Narrow.tolerance_le_cutoff hr hα l.val
  · simp_rw [hv]
    exact hm.packet_one hA hr.toSchedule (support M)
  · rw [hρ]
    exact Damping.Waits.clock_le_err hr.rpos hr.growth hr.one _
  intro l hl
  rw [hD,hρ]
  exact active_drag_at hf e hij l hl

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
