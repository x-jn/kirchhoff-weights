module

public import Unified.PacketBandsPast
public import Unified.InverseBandsClock
public import Unified.RetimingRead

@[expose] public section

/-!
# Pulling back the old centre and the old passive slots

At an old section the marked label can have a nonzero restored
velocity. The active axes and passive slots never read that label.
Their values therefore agree with the old chart through the shared
terminal node.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {Y₁ : cl.State} {Z₁ : cl.SideValues}

theorem Valid.reindexed (h : x.Valid u B C e) (ht : Clock.Retiming x.cl cl.previous)
    (hy : ∀ a : Fin (M+1), a.val < M → ∀ i j,
      Y₁ a i j = x.point (cl.label a i j) (cl.stamp a i)) :
    (fun j : Fin M => Y₁ j.castSucc) = (ht.path x.path).1 := by
  funext l i j
  have ht' : cl.stamp l.castSucc i = cl.previous.stamp l i :=
    (cl.stamp_eq l.castSucc i).trans (cl.previous.stamp_eq l i).symm
  have hs := (cl.previous.stamp_le l i).trans_eq ht.N
  have hn : cl.previous.label l i j ≠ x.cl.omitted (cl.previous.stamp l i) :=
    fun he => cl.previous.label_ne_low l i j (he.trans (ht.omitted hs).symm)
  exact (hy l.castSucc l.isLt i j).trans
    ((congrArg (x.point (cl.label l.castSucc i j)) ht').trans
      ((x.g.pointAt_other x.path x.κ hs hn).trans
        ((ht.read h.matches_path _ _).symm.trans
          (cl.previous.read_active (ht.preserves_matches h.matches_path) l i j))))

theorem slot_read (x : PacketShot d c p M) (ht : Clock.RetainedClock x.cl cl)
    (l : cl.Slot) (j : l.Local cl.N) (hj : l.index j ≤ cl.center M) :
    x.point (cl.slotLabel l) (l.index j) = x.cl.read (l.index j) (cl.slotLabel l) x.path := by
  have hs : l.index j ≤ x.cl.N := hj.trans_eq (ht.center le_rfl).symm
  apply x.g.pointAt_other x.path x.κ hs
  rw [Clock.omitted,ht.mark hs]
  exact cl.slot_ne_low l j

theorem reindexed_slots (x : PacketShot d c p M) (ht : Clock.RetainedClock x.cl cl)
    (hz : ∀ l : cl.Slot, ∀ j : l.Local cl.N, l.index j ≤ cl.center M →
      (cl.slotLabel l).1 + K + 3 ≤ M/4 →
      Z₁ l j = x.point (cl.slotLabel l) (l.index j)) :
    ∀ l : cl.Slot, (cl.slotLabel l).1 + K + 3 ≤ M/4 →
      ∀ j : l.Local cl.N, l.index j ≤ cl.center M →
      Z₁ l j = x.cl.read (l.index j) (cl.slotLabel l) x.path :=
  fun l hl j hj => (hz l j hj hl).trans (x.slot_read ht l j hj)

end PacketShot
end Damping.Clusters.Certified

