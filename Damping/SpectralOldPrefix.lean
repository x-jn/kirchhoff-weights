module

public import Damping.SpectralOldTrial
public import Weights.ClusterStage

@[expose] public section

/-!
# The retained clock in a longer packet trial

Only the outgoing waits on retained edges enter a retained period.
The physical lengths and the distinguished labels agree up to the
shared last section. The additional zero coordinates have no cost
except for the already budgeted spectral widths.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law lift base)
open Damping.Waits (middle nodeStart edgeSteps)

variable {σ σ₀ : Type} {p p₀ M M₀ : ℕ}

structure RetainedClock (c₀ : Clock σ₀ p₀ M₀) (c : Clock σ p M) : Prop where
  size : M₀ ≤ M
  short : c₀.short = c.short
  long : c₀.long = c.long
  out : ∀ j < M₀, c₀.out j = c.out j

namespace RetainedClock
variable {c : Clock σ p M} {c₀ : Clock σ₀ p₀ M₀} (h : RetainedClock c₀ c)
include h

theorem center {j : ℕ} (hj : j ≤ M₀) : c₀.center j = c.center j := by
  unfold Clock.center middle nodeStart
  rw [h.short,h.long]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [edgeSteps,edgeSteps,h.out k ((Finset.mem_range.mp hk).trans_le hj)]

theorem le : c₀.N ≤ c.N :=
  (h.center le_rfl).trans_le (c.strict.monotone h.size)

theorem owner {s : ℕ} (hs : s < c₀.N) : c₀.owner s = c.owner s := by
  have ha := c₀.owner_mem s
  have hk : c₀.owner s < M₀ := c₀.strict.lt_iff_lt.mp (ha.1.trans_lt hs)
  rw [h.center hk.le,h.center hk] at ha
  exact (c.owner_eq ha.1 ha.2).symm

theorem mark {s : ℕ} (hs : s ≤ c₀.N) : c₀.mark s = c.mark s := by
  rcases hs.eq_or_lt with he|hl
  · rw [he,c₀.mark_center M₀,show c₀.N = c.center M₀ from h.center le_rfl,c.mark_center]
  have hk : c₀.owner s < M₀ := c₀.strict.lt_iff_lt.mp ((c₀.owner_mem s).1.trans_lt hl)
  rw [Clock.mark,Clock.mark,h.center hk.le,h.out _ hk,h.owner hl]

theorem inclusion : support M₀ ⊆ support M :=
  fun _ hi => mem_support.mpr ((mem_support.mp hi).trans_le h.size)

theorem unit (a R : ℝ) {i : ℕ} (hi : i < c₀.N) :
    timeUnit a R c₀.short c₀.long c₀.out i = timeUnit a R c.short c.long c.out i := by
  rw [timeUnit_edge,timeUnit_edge]
  change (Damping.Waits.freq R a (c₀.owner i / 4))⁻¹ = (Damping.Waits.freq R a (c.owner i / 4))⁻¹
  rw [h.owner hi]

variable [NeZero p] [NeZero p₀]
  {D : Label → Param} {r : Label → ℝ} {ν : ∀ i, Measure (Band (D i) (r i))}
  {a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M))}
  {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M₀))}

theorem common {b R : ℝ} {i : ℕ} (hi : i < c₀.N)
    (hβ : a₀.β = a.β) (hT : a₀.T = a.T)
    (h₀ : a₀.ρ = timeUnit b R c₀.short c₀.long c₀.out)
    (h₁ : a.ρ = timeUnit b R c.short c.long c.out)
    (hθ : ∀ u ≤ c₀.N, a₀.θ u = a.θ u) :
    PacketSystem.CommonFlight a₀ a i := by
  have hs := hi.trans_le h.le
  refine ⟨hi,hs,h.inclusion,hβ,hT,?_,hθ i hi.le,hθ _ hi,?_,?_⟩
  · rw [h₀,h₁,h.unit _ _ hi]
  · rw [c₀.marked_val a₀.start hi.le,c.marked_val a.start hs.le,omitted,omitted,h.mark hi.le]
  rw [c₀.marked_val a₀.start hi,c.marked_val a.start hs,omitted,omitted,h.mark hi]

omit h in
theorem base_read (c₀ : Clock σ₀ p₀ M₀) (z₀ : c₀.Path) (i : ℕ) (j : support M)
    {D₀ : support M₀ → Param} {r₀ : support M₀ → ℝ}
    (κ₀ : ℕ → Packets D₀ r₀ → ℝ) :
    base (support M₀) (support M) ((c₀.packetPath z₀ κ₀).base i) j =
      c₀.read i j.val z₀ := by
  by_cases hj : j.val ∈ support M₀
  · rw [Extension.base_in _ _ hj]
    rfl
  rw [Extension.base_out _ _ hj,c₀.read_off _ hj]
  rfl

theorem old_small [∀ i, IsProbabilityMeasure (ν i)] {b R α m H T B C : ℝ}
    {Z : ℕ → ℝ} {k J i : ℕ}
    (g : FrequencyBudget b R α m H T B C Z c.short c.long k J)
    (u : PacketSystem.CommonFlight a₀ a i)
    (z₀ : c₀.Path) (κ₀ : ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M₀) → ℝ)
    (hp : ∀ j : support M₀, j.val ∉ activeAt (wholeEdge c₀.short c₀.long c₀.out i) →
      ‖c₀.read i j.val z₀‖ ≤ Damping.Waits.cutoff α c₀.short j.val.1) :
    Damping.Arcs.boost H T * (Damping.Arcs.ceiling H *
      (4 * initialBudget (stageWeight R b c.short c.long c.out (support M) i)
        (fun j => tolerance (Damping.Waits.freq R b j.val.1))
        (base (support M₀) (support M) (a₀.point z₀ κ₀ i)))) ≤ 1 := by
  have hw : stageWeight R b c.short c.long c.out (support M) i
      (c.marked a.start i) = 1 :=
    Damping.Clusters.Narrow.edgeWeight_active (c.marked_active a.start u.step)
  rw [← initialBudget_replaceV _ hw _ 0,Extension.base_replace _ u.low,
    a₀.trimmed _ _ u.old.le]
  refine g.initial _ _ _ ?_
  intro j hj
  by_cases hj₀ : j.val ∈ support M₀
  · rw [Extension.base_in _ _ hj₀]
    have he : wholeEdge c₀.short c₀.long c₀.out i = wholeEdge c.short c.long c.out i :=
      h.owner u.old
    rw [← he] at hj
    rw [← h.short]
    exact hp ⟨_,hj₀⟩ hj
  rw [Extension.base_out _ _ hj₀,norm_zero]
  exact (Real.exp_pos _).le

end RetainedClock
end Kirchhoff.Unified.Stage.Restore.Clock

