module

public import Unified.PacketInversePassive
public import Unified.TrialModel
public import Damping.SparseReading

@[expose] public section

/-!
# Passive invariance for the central readings of a packet trial

The packet system supplies the exponent and each transfer. The active
comparison can use any target satisfying the weighted displacement bound.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Cascade.Directions Cascade.EdgeTypes Weights.Phase
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Weights.Cluster (Band Param Packets)
open Weights.Inverse (Energy)
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ β H E L B C : ℝ}
    {e : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}

local notation "box₀" => c.trial a R α μ H q.J E V K Y Z E₀

def PassivePrefix (c : Clock σ p (M+1)) (q : Passive.Constants) (a R α μ : ℝ) (V : ℕ → ℝ)
    (e : ℕ → ℕ) (K : ℕ) (route : HalfStay.Route)
    (P Q : Periods (S (p := p) (σ := σ))) (Y : c.State) (Z : c.SideValues)
    (F : Trace Label) (A : Label → ℕ → Op) : Prop :=
  0 < M → ∃ (G : Trace Label) (U : Label → ℕ → Op),
    Passive.PacketData q α μ c.short c.long e K M U G.duration route ∧
    c.PacketChanges q a R α V K F G A U ∧
    ∀ i : c.Slot, (c.slotLabel i).1+K+3 ≤ M/4 →
      c.OldEquations a R e K F G U i (i.vector P Q) (i.active Y) (Z i)

theorem packet_caps
    (uniform : Passive.Uniform q a R α μ V c.short c.long K W)
    (hw : Allowed c.short c.long W c.out)
    (hfreq : Damping.Sparse.FrequencyBox a R β B L C ω γ V c.short c.long)
    (he : c.out = Weights.Phase.outgoing c.short c.long e) (hK : 1 ≤ K)
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hy : ∀ i : c.Slot, ‖i.active Y‖ ≤ q.E*i.factor α)
    (hz : ∀ i : c.Slot, ∀ j, ‖Z i j‖ ≤ Damping.Waits.cutoff α c.short (c.slotLabel i).1)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hp : ∀ i : c.Slot, i.future = false →
      route.U (c.slotLabel i) (introEdge (c.slotLabel i)) = ofPairOp (P (c.m.kind i.edge) i.pair))
    (hf : ∀ i : c.Slot, i.future = true →
      route.U (c.slotLabel i) (removeEdge (c.slotLabel i)+1) = ofPairOp (Q (c.m.kind i.edge) i.pair))
    {X : (box₀).box → c.State} {stop : (box₀).box → ℕ → Packets D r → ℝ}
    (hcentre : ∀ t : (box₀).box, g.Centre β γ ω t.val (stop t) a R)
    (ht : ∀ t : (box₀).box, Passive.PacketData q α μ c.short c.long e K (M+1)
      (g.external a R β γ ω t.val (stop t)) (g.phaseTime t.val (stop t)) route)
    (hold : ∀ t : (box₀).box, PassivePrefix c q a R α μ V e K route P Q Y Z
      (g.phaseTrace β γ ω t.val (stop t)) (g.external a R β γ ω t.val (stop t)))
    (hnew : ∀ (t : (box₀).box) (i : c.Slot), i.future = true → (c.slotLabel i).1+K+3 ≤ M/4 →
      Passive.NewComparison q a R α μ V c.short c.long c.out K M (c.slotLabel i).1 c.N
        (g.external a R β γ ω t.val (stop t) (c.slotLabel i))
        (g.exponent t.val (stop t) i) (i.model (Z i))) :
    (box₀).Caps P Q (fun t => c.bandProducts e K (g.matrix t.val (stop t))) X
      (fun t => g.transfer t.val (stop t)) (fun t => g.exponent t.val (stop t)) := by
  refine c.passive_caps box₀ uniform hS rfl rfl rfl hy hz (fun _ _ => rfl)
    (fun _ _ => rfl) hl hr ?_
  intro t i
  have hc := hcentre t
  rw [← bandProducts_matrix hc.table,← g.matrix_slot,← hc.table _ (c.slotLabel_mem i),hc.loss]
  let F := g.phaseTrace β γ ω t.val (stop t)
  let A := g.external a R β γ ω t.val (stop t)
  have hread := c.reading_of_products (T := A) (K := K) (e := e) hl hr hp hf i
  refine c.prepares_of_packets (F := F) (ht t) hK ?_ he i hread ?_
  · intro j _
    exact uniform.clock hw (hfreq.labels j).beta (hfreq.labels j).sign (hfreq.labels j).ceiling
  by_cases hm : 0 < M
  · obtain ⟨G,U,u,hstep,heq⟩ := hold t hm
    refine c.compared_of_packets u he uniform.damping.toReady.toSchedule hK i hread
      (heq i) (fun _ => hstep) ?_
    intro hb ho
    have hn := hnew t i hb ho
    rw [hc.loss] at hn
    exact hn
  intro ho
  omega

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
