module

public import Unified.RestoreChain
public import Weights.ClusterClock

@[expose] public section

/-!
# The signed layout as coordinates for a central packet candidate

Only the two real coordinates of each retained label enter the
finite state. The value at the marked low label is filled by the
energy formula in the packet solution.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Weights.Cluster (Candidate Param Packets wholeEdge)
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

theorem omitted_mem (h : 0 < c.N) {s : ℕ} (hs : s ≤ c.N) : c.omitted s ∈ support M := by
  cases s with
  | zero => exact (c.low_mem_of_step h).1
  | succ s => exact (c.low_mem_of_step hs).2

def marked (h : 0 < c.N) (s : ℕ) : support M :=
  ⟨c.omitted (min s c.N),c.omitted_mem h (min_le_right _ _)⟩

theorem marked_val (h : 0 < c.N) {s : ℕ} (hs : s ≤ c.N) :
    (c.marked h s).val = c.omitted s := by simp [marked,min_eq_left hs]

theorem marked_active (h : 0 < c.N) {s : ℕ} (hs : s < c.N) :
    (c.marked h s).val ∈ activeAt (wholeEdge c.short c.long c.out s) := by
  rw [c.marked_val h hs.le]
  change low (c.mark s) ∈ activeAt (c.owner s)
  unfold mark
  split
  · exact low_mem _ false
  exact low_mem _ true

variable {D : support M → Param} {r : support M → ℝ}

def packetPath (z : c.Path) (clock : ℕ → Packets D r → ℝ) : Candidate D r where
  base i j := c.read i j.val z
  value := c.energyAt z
  clock := clock

theorem packetPath_zero (h : 0 < c.N) (z : c.Path) (clock : ℕ → Packets D r → ℝ)
    {i : ℕ} (hi : i ≤ c.N) : (c.packetPath z clock).base i (c.marked h i) = 0 := by
  change c.read i (c.marked h i).val z = 0
  rw [c.marked_val h hi,omitted,c.read_low]
  rfl

def report (P : ℕ → Label → ℝ × ℝ) : c.State :=
  fun e i j => P (c.stamp e i) (kept p c.tag e.val (side (i.val+1)) j)

theorem report_eq (P : ℕ → Label → ℝ × ℝ)
    (e : Fin M) {i j : c.Time e} (h : j.val = i.val + 1) (k : c.Axis e) :
    c.report P e i k = P (c.stamp e i) (c.label e j k) := by
  simp only [report,label,h]

/-- The three update equations in finite coordinates. -/
structure PacketEquations (z : c.Path) (P : ℕ → Label → ℝ × ℝ) (loss : ℕ → ℝ) : Prop where
  matches_path : c.Matches z
  active : Weights.Inverse.Orbit c.m (c.report P) z.1
  passive : ∀ b : c.Slot, ∀ u v : b.Local c.N, b.index v = b.index u + 1 →
    z.2.1 b v = P (b.index u) (c.slotLabel b)
  account : ∀ n : Fin c.N, z.2.2 n.succ = z.2.2 n.castSucc - loss n.val

variable {c} {z : c.Path} {P : ℕ → Label → ℝ × ℝ} {loss : ℕ → ℝ}

theorem PacketEquations.ordinary (q : c.PacketEquations z P loss)
    {s : ℕ} (hs : s < c.N) (l : Label) (hl : l ∈ support M) (hn : l ≠ c.omitted (s+1)) :
    c.read (s+1) l z = P s l := by
  obtain ⟨e,i,j,rfl,hij⟩ := c.locate hs
  rw [← c.stamp_succ e hij] at hn ⊢
  by_cases ha : l ∈ activeAt e.val
  · obtain ⟨k,rfl⟩ := c.label_covers e j ha hn
    rw [c.read_active q.matches_path, q.active e i j hij, c.report_eq P e hij]
  obtain ⟨b,u,v,rfl,hu,hv⟩ := c.passive_step hl e i j hij ha
  rw [← hu,← hv,c.read_passive q.matches_path,q.passive b u v (by rw [hu,hv,c.stamp_succ e hij])]

theorem PacketEquations.budget (q : c.PacketEquations z P loss)
    {s : ℕ} (hs : s < c.N) : c.energyAt z (s+1) + loss s = c.energyAt z s := by
  rw [c.energyAt_eq z hs,c.energyAt_eq z hs.le]
  exact eq_sub_iff_add_eq.mp (q.account ⟨s,hs⟩)

end Kirchhoff.Unified.Stage.Restore.Clock
