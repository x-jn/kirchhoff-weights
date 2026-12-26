module

public import Unified.PacketInverseRecord
public import Unified.RestorePast

@[expose] public section

/-!
# The initial passive bound from the solved packet recurrence

The passive matrix, exponent and chosen vector use the same central
frequency. The reduced products on the larger set of test labels
enter through their exact restriction to the slot.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Cascade.Directions Cascade.EdgeTypes Weights.Phase
open Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Weights.Cluster (Band Param Packets)
open Weights.Inverse
open Cascade.MarkedFrames (Block)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p M}
    {q : Passive.Constants} {a R α μ β θ : ℝ}
    {e : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {z : c.Path} {κ : ℕ → Packets D r → ℝ} {V : ℕ → ℝ}

local notation "A₀" => g.external a R β γ ω z κ
local notation "D₀" => g.phaseTime z κ

theorem tracked_packet
    (uniform : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hβ : β ≤ 1) (hγ : ∀ i ∈ support M, 0 ≤ γ (ω i) ∧ 1 + γ (ω i) ≤ V i.1)
    (hl : ∀ k j, Block (P k j))
    (hperiod : ∀ l : c.Slot, l.future = false →
      route.U (c.slotLabel l) (introEdge (c.slotLabel l)) =
        ofPairOp (P (c.m.kind l.edge) l.pair))
    (hc : g.Centre β γ ω z κ a R)
    (hband : PreparedBands route c.short c.long e K M A₀ q.B q.c θ μ)
    (ht : Passive.PacketData q α μ c.short c.long e K M A₀ D₀ route) :
    c.TrackedPast q a R α μ V K W route P Q (c.bandProducts e K (g.matrix z κ))
      (g.transfer z κ) (g.exponent z κ) := by
  intro l hf _
  have hm := c.slotLabel_mem l
  have hi : 1 ≤ (c.slotLabel l).1 := by rw [(c.slotLabel_intro l hf).1]; omega
  have hclock := uniform.clock hp hβ (hγ _ hm).1 (hγ _ hm).2
  have hend : pastStop c.short c.long e (c.slotLabel l) = l.inner := by
    rw [pastStop,common_middle,he,c.past_inner l hf]
  obtain ⟨hu,hv⟩ := c.slot_past_endpoint (Q := Q) (r := route) l hf hl (hperiod l hf)
  have hdata := ht.past _ (mem_support.mp hm) hi _ hu hv
  have htrack := (hband _).2.1 (mem_support.mp hm).le
  rw [hend] at htrack
  rw [hend,hc.table _ hm,g.matrix_slot] at hdata
  refine ⟨e,D₀,divisors route c.short c.long e A₀ (c.slotLabel l),β,γ (ω (c.slotLabel l)),
    he,hclock,?_,?_,hdata,fun _ => divisors_one ..,htrack⟩
  · rw [hc.loss]
  rw [c.bandProducts_past _ _ _ l hf,pastProduct,hend,g.matrix_slot]

theorem record_prepared {b : c.Box} {X : b.box → c.State}
    {stop : b.box → ℕ → Packets D r → ℝ} {t : b.box}
    (uniform : Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (he : Weights.Phase.outgoing c.short c.long e = c.out)
    (hβ : β ≤ 1) (hγ : ∀ i ∈ support M, 0 ≤ γ (ω i) ∧ 1 + γ (ω i) ≤ V i.1)
    (hl : ∀ k j, Block (P k j))
    (hr : ∀ k j, Block (Q k j))
    (hK : 2 ≤ K) (hS : ∀ i, c.short (i+1) ≤ 2*c.short i)
    (hroute : PreparationRate route μ)
    (hperiod : ∀ l : c.Slot, l.future = false →
      route.U (c.slotLabel l) (introEdge (c.slotLabel l)) =
        ofPairOp (P (c.m.kind l.edge) l.pair))
    (hc : g.Centre β γ ω t.val (stop t) a R)
    (hband : PreparedBands route c.short c.long e K M
      (g.external a R β γ ω t.val (stop t)) q.B q.c θ μ)
    (ht : Passive.PacketData q α μ c.short c.long e K M
      (g.external a R β γ ω t.val (stop t)) (g.phaseTime t.val (stop t)) route)
    (hsmall : c.Small α t.val)
    (hs : b.Solves P Q (fun y => c.report (g.response y.val (stop y))) X
      (fun y => c.bandProducts e K (g.matrix y.val (stop y)))
      (fun y => g.transfer y.val (stop y)) (fun y => g.exponent y.val (stop y))
      (fun y => g.cost y.val (stop y)) t) :
    Record c q a R α μ e K route θ P Q (X t) t.val
      (g.phaseTrace β γ ω t.val (stop t)) (g.external a R β γ ω t.val (stop t)) ∧
    c.Prepared μ t.val := by
  have hx := tracked_packet (Q := Q) uniform hp he hβ hγ hl hperiod hc hband ht
  exact ⟨record_of_solves hc hband ht hs,
    prepared_of_solves hs uniform hK hS hl hr hsmall hroute hx⟩

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

