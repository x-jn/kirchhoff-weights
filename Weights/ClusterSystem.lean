module

public import Weights.ClusterLayout
public import Weights.ClusterTransition
public import Weights.ClusterPropagate

@[expose] public section

/-!
# The three components of the finite map for packets

All evaluations are made on the same generated trajectory and at its
own stopped time. Resolving the passive recurrence requires only the
marked frequency to be positive. The loss uses the entire probability
law on each packet.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes
open Cascade.Directions (asPair Op)
open Cascade.Trial.Active (Periods)
open MeasureTheory Weights.Cluster
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p M)

structure PacketSystem (D : support M → Param) (r : support M → ℝ)
    (ν : ∀ j, Measure (Band (D j) (r j))) where
  start : 0 < c.N
  β : ℝ
  T : ℝ
  ρ : ℕ → ℝ
  θ : ℕ → ℝ
  elastic : 0 ≤ β
  time : 0 ≤ T
  damping : ∀ i, dissipative ν (phase D r (ρ i))

namespace PacketSystem

variable {c} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

def response (i : ℕ) (l : Label) : ℝ × ℝ :=
  if h : l ∈ support M then
    central ((c.packetPath z κ).arrival a.elastic a.damping a.time
      (c.marked a.start) a.θ i) ⟨l,h⟩ else 0

def transfer (b : c.Slot) : ℕ → Op :=
  (c.packetPath z κ).reduced a.elastic a.damping a.time (c.marked a.start) a.θ c.N
    ⟨c.slotLabel b,c.slotLabel_mem b⟩

def exponent (b : c.Slot) : ℕ → ℝ :=
  (c.packetPath z κ).exponent a.elastic a.damping a.time (c.marked a.start) a.θ
    ⟨c.slotLabel b,c.slotLabel_mem b⟩

def cost : ℕ → ℝ :=
  (c.packetPath z κ).spent a.elastic a.damping a.time (c.marked a.start) a.θ

theorem transfer_det (b : c.Slot) (s : ℕ) : (a.transfer z κ b s).det = 1 :=
  (c.packetPath z κ).reduced_det a.elastic a.damping a.time
    (c.marked a.start) a.θ c.N ⟨_,c.slotLabel_mem b⟩ s

theorem response_apply (i : ℕ) (j : support M) :
    a.response z κ i j.val =
      central ((c.packetPath z κ).arrival a.elastic a.damping a.time
        (c.marked a.start) a.θ i) j := by
  rw [response,dite_eq_left j.property]

theorem state_slot (hz : c.Matches z) (b : c.Slot) (u : b.Local c.N) :
    (c.packetPath z κ).state a.elastic a.damping a.time (c.marked a.start) a.θ
      (b.index u) ⟨_,c.slotLabel_mem b⟩ = z.2.1 b u := by
  have hn : (⟨_,c.slotLabel_mem b⟩ : support M) ≠ c.marked a.start (b.index u) := by
    intro he
    have hh := congrArg Subtype.val he
    rw [c.marked_val a.start (b.index_le (c.inner_le b) u)] at hh
    exact c.slot_ne_low b u hh
  rw [Candidate.state,restored,replaceV,ite_eq_right hn]
  exact c.read_passive hz b u

theorem response_slot (hz : c.Matches z) (hD : ∀ j, 0 < (D j).1)
    (b : c.Slot) (u : b.Local c.N) (hi : b.index u < c.N) :
    a.response z κ (b.index u) (c.slotLabel b) =
      asPair (Passive.physical (a.transfer z κ b) (a.exponent z κ b) (b.index u)
        (asPair.symm (z.2.1 b u))) := by
  rw [response,dite_eq_left (c.slotLabel_mem b),← a.state_slot z κ hz b u]
  exact (c.packetPath z κ).arrival_central a.elastic a.damping a.time
    (c.marked a.start) a.θ ⟨_,c.slotLabel_mem b⟩ (hD _) hi

theorem equations_of_solves {B : c.Box} {P Q : Periods (S (p := p) (σ := σ))}
    {X : B.box → c.State} {T : B.box → Weights.Inverse.Bands c.m S}
    {stop : B.box → ℕ → Packets D r → ℝ} {t : B.box}
    (hD : ∀ j, 0 < (D j).1)
    (h : B.Solves P Q (fun y => c.report (a.response y.val (stop y))) X T
      (fun y => a.transfer y.val (stop y)) (fun y => a.exponent y.val (stop y))
      (fun y => a.cost y.val (stop y)) t) :
    c.PacketEquations t.val (a.response t.val (stop t)) (a.cost t.val (stop t)) ∧
    c.energyAt t.val 0 = B.E := by
  obtain ⟨ho,hj,_,ha,_,hp,h0,he⟩ := h
  have hm : c.Matches t.val := ⟨hj,ha⟩
  refine ⟨⟨hm,ho,?_,he⟩,?_⟩
  · intro b u v huv
    have hs : b.index u < c.N := by have := b.index_le (c.inner_le b) v; omega
    exact (hp b u v huv).trans (a.response_slot _ _ hm hD b u hs).symm
  rw [c.energyAt_eq t.val (Nat.zero_le c.N)]
  exact h0

end PacketSystem
end Kirchhoff.Unified.Stage.Restore.Clock
