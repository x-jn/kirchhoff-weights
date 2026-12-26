module

public import Weights.ClusterSystem
public import Weights.ClusterReserve

@[expose] public section

/-!
# From the fixed point to agreement of every spectral packet

The only energy reserve needed explicitly is the initial one. The
subsequent signed margins are supplied by the transverse crossings.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade Cascade.EdgeTypes
open Cascade.Trial.Active (Periods)
open MeasureTheory Weights.Cluster

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {z : c.Path} {κ : ℕ → Packets D r → ℝ} {B C : ℝ}

theorem agreement (q : c.PacketEquations z (a.response z κ) (a.cost z κ))
    (s : (c.packetPath z κ).Scale (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) a.θ c.N B C)
    (hb : a.β + c.energyAt z 0 + 1 ≤ B)
    (hm : 0 ≤ c.margin a.β z 0) (hθ : ∀ i ≤ c.N, |a.θ i| = 1)
    (ht : ∀ i < c.N, 0 < (c.packetPath z κ).duration a.elastic a.damping a.time
      (c.marked a.start) a.θ i)
    (hx : ∀ i < c.N, (a.response z κ i (c.omitted (i+1))).1 = 0)
    (hv : ∀ i < c.N, 3 * tolerance (r (c.marked a.start (i+1))) ≤
      a.θ (i+1) * (a.response z κ i (c.omitted (i+1))).2) :
    (c.packetPath z κ).Agreement a.elastic a.damping a.time (c.marked a.start) a.θ c.N := by
  refine Candidate.Agreement.of_sections a.elastic a.damping a.time s hb ht ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [← sq_abs,hθ i hi,one_pow]
  · rw [c.packet_reserve ν a.start a.β z κ (Nat.zero_le c.N)]
    exact sub_le_self _ hm
  · intro i hi
    rw [c.packetPath_zero a.start z κ hi,← a.response_apply z κ i,
      c.marked_val a.start hi,hx i hi]
    rfl
  · intro i hi j hj
    have hn : j.val ≠ c.omitted (i+1) := by
      intro h
      exact hj (Subtype.ext (h.trans (c.marked_val a.start hi).symm))
    exact (q.ordinary hi j.val j.property hn).trans (a.response_apply z κ i j)
  · exact fun _ hi => q.budget hi
  intro i hi
  rw [← a.response_apply z κ i,c.marked_val a.start hi]
  exact hv i hi

theorem after_fixed_point {b : c.Box} {P Q : Periods (S (p := p) (σ := σ))}
    {X : b.box → c.State} {T : b.box → Weights.Inverse.Bands c.m S}
    {stop : b.box → ℕ → Packets D r → ℝ} {t : b.box}
    (hD : ∀ j, 0 < (D j).1)
    (h : b.Solves P Q (fun y => c.report (a.response y.val (stop y))) X T
      (fun y => a.transfer y.val (stop y)) (fun y => a.exponent y.val (stop y))
      (fun y => a.cost y.val (stop y)) t)
    (s : (c.packetPath t.val (stop t)).Scale (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) a.θ c.N B C)
    (hb : a.β + b.E + 1 ≤ B)
    (hm : 0 ≤ c.margin a.β t.val 0) (hθ : ∀ i ≤ c.N, |a.θ i| = 1)
    (ht : ∀ i < c.N, 0 < (c.packetPath t.val (stop t)).duration a.elastic a.damping a.time
      (c.marked a.start) a.θ i)
    (hx : ∀ i < c.N, (a.response t.val (stop t) i (c.omitted (i+1))).1 = 0)
    (hv : ∀ i < c.N, 3 * tolerance (r (c.marked a.start (i+1))) ≤
      a.θ (i+1) * (a.response t.val (stop t) i (c.omitted (i+1))).2) :
    c.energyAt t.val 0 = b.E ∧
    (c.packetPath t.val (stop t)).Agreement a.elastic a.damping a.time
      (c.marked a.start) a.θ c.N := by
  obtain ⟨q,h0⟩ := a.equations_of_solves hD h
  exact ⟨h0,a.agreement q s (by rwa [h0]) hm hθ ht hx hv⟩

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
