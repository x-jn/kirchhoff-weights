module

public import Unified.PacketInverseEnds

@[expose] public section

/-!
# The endpoint terms for one full packet trial

Only the displacement between the trial parameter and its proposed
value enters this step. The previous line estimates include the
terminal products truncated by the earlier clock.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Cascade Cascade.Directions Cascade.EdgeTypes Weights.Phase
open Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Weights.Cluster (Band Param Packets)
open Weights.Inverse Bootstrap Metric

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ β H E L B C : ℝ}
    {e : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {θ κ η Λ κₜ ρ H₂ : ℝ}
    {ref : Reference c.m S (ℝ × ℝ)} {model : Parameters c.m (ℝ × ℝ)}

local notation "box₀" => c.trial a R α μ H q.J E V K Y Z E₀

theorem packet_ends
    (h : ActiveScale a R α μ β η C q.J H L Λ κₜ ρ H₂ K W V c.short c.long)
    (ha : Allowed c.short c.long W c.out)
    (hm : Prefix (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
      I a R α C V Y ref model)
    (hin : ∀ e i, model e i ∈ closedBall (β,E) (η/2))
    (hreg : Regular ref I α L (closedBall (β,E) η))
    (hext : ExternalSize ref I μ L (closedBall (β,E) η))
    (hB : 0 ≤ B)
    (hB₁ : 2 * (L * (energyCap a H μ + 1)) ≤ Weights.Inverse.budget H₂ B)
    (hB₂ : 2*C + 2*L*allowance L 1 ≤ Weights.Inverse.budget H₂ B)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hw : AngleReady a R α V c.short c.long K W (q.C*q.F) q.B q.c
      (boundaryCost q.B q.c μ α (q.C*q.F)) 1)
    (he : ∀ j, e j ≤ W) (hclock : c.out = Weights.Phase.outgoing c.short c.long e)
    (hK : 2 ≤ K) (hr : Prepared route K) (hrate : PreparationRate route μ)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ i : c.Slot, i.future = false →
      route.U (c.slotLabel i) (introEdge (c.slotLabel i)) = ofPairOp (P (c.m.kind i.edge) i.pair))
    (hf : ∀ i : c.Slot, i.future = true →
      route.U (c.slotLabel i) (removeEdge (c.slotLabel i)+1) = ofPairOp (Q (c.m.kind i.edge) i.pair))
    (hθ : θ ∈ Set.Icc 0 κ)
    {stop : (box₀).box → ℕ → Packets D r → ℝ}
    (hcentre : ∀ t : (box₀).box, g.Centre β γ ω t.val (stop t) a R)
    (hband : ∀ t : (box₀).box, PreparedBands route c.short c.long e K (M+1)
      (g.external a R β γ ω t.val (stop t)) q.B q.c θ μ)
    (hold : ∀ t : (box₀).box, PrefixLines c q a R α μ V e K route θ P Q Y
      (evaluate ref model) (g.external a R β γ ω t.val (stop t)))
    (hshift : ∀ t : (box₀).box, ∀ e (i : c.Time e),
      dist (model e i) (g.sourceParams t.val (stop t) e i) ≤
        weight a R α V c.short c.long c.out K M (c.stamp e i) * (energyCap a H μ+1))
    (t : (box₀).box) :
    EndComparisons c.m I P Q α (c.trialScale a R α V K)
      (c.bandProducts e K (g.matrix t.val (stop t))) Y
      (evaluate ref (g.sourceParams t.val (stop t))) (Weights.Inverse.budget H₂ B) := by
  have hq' := (h.trial.packet_bound (c := c) (q := g.sourceParams t.val (stop t))
    (t := t) hm hin hreg (hshift t)).1
  have hin' : ∀ e i, model e i ∈ closedBall (β,E) η :=
    fun e i => closedBall_subset_closedBall (half_le_self h.trial.room.1.le) (hin e i)
  have hc := bands_close t.val (stop t) hr hK hθ.1 hθ.2
    (hcentre t).table (hband t) hl hq hp hf
  have hn := (hold t).retain u hw he hclock hK hr hrate (hband t)
    (fun j _ => g.external_det a R β γ ω t.val (stop t) j) hl hq hp hf
  rw [bandProducts_matrix (hcentre t).table] at hn
  exact transition_ends (kind := c.m.kind) h.tail.toSchedule ha h.tail.gap h.tail.external
    hreg hext hin' hq' (fun e i => (dist_comm ..).trans_le (hshift t e i))
    h.trial.const.2.2.2.1 (Weights.Inverse.budget_pos h.bound hB).le hB₁ hB₂ hl hq hc
    (c.bandProducts_fixed ..) (hm.model h.tail.toSchedule h.trial.const.1)
    ((hold t).align hm.2) hn

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
