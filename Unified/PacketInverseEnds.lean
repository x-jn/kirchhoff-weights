module

public import Unified.PacketInversePassive
public import Unified.PacketSampleSource
public import Unified.PacketSampleBound
public import Unified.InverseForecast

@[expose] public section

/-!
# Transporting the lines when the packet support grows

Both readings of a shared switch use the actual integral parameters.
The old interval can be empty, and a future product may already end
strictly before the next append point.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Cascade Cascade.Directions Cascade.EdgeTypes Weights.Phase
open Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Weights.Cluster (Band Param Packets)
open Weights.Inverse Bootstrap Metric
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ β H E L B C : ℝ}
    {e : ℕ → ℕ} {route : HalfStay.Route}
    {P Q : Periods (S (p := p) (σ := σ))}
    {D : support (M+1) → Param} {r : support (M+1) → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {A U : Label → ℕ → Op} {F G : Trace Label} {θ : ℝ}

theorem PacketChanges.common (h : c.PacketChanges q a R α V K F G A U) (e : ℕ → ℕ) :
    c.CommonSteps e K a R α (q.C*q.F) V U A := by
  intro b hb j hj i _ hn
  have hi : c.slotLabel b ∈ support M := c.previous.slotLabel_mem (b.predecessor hb)
  rw [norm_sub_rev,mul_assoc]
  exact (h _ hi j hj).near hn

namespace PacketSystem

def PrefixLines (c : Clock σ p (M+1)) (q : Passive.Constants) (a R α μ : ℝ)
    (V : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (route : HalfStay.Route) (θ : ℝ)
    (P Q : Periods (S (p := p) (σ := σ))) (Y X : c.State)
    (A : Label → ℕ → Op) : Prop :=
  0 < M → ∃ U : Label → ℕ → Op,
    PreparedBands route c.short c.long e K M U q.B q.c θ μ ∧
    (∀ i ∈ support M, ∀ j, (U i j).det = 1) ∧
    OnLines c.previous.m I P Q (c.previous.bandProducts e K U)
      (fun j : Fin M => X j.castSucc) (fun j : Fin M => Y j.castSucc) ∧
    c.CommonSteps e K a R α (q.C*q.F) V U A

variable {X : c.State}

theorem PrefixLines.align (h : PrefixLines c q a R α μ V e K route θ P Q Y X A)
    (hn : Y (Fin.last M) = X (Fin.last M)) : Aligned c.m I P Q X Y := by
  by_cases hm : 0 < M
  · obtain ⟨U,_,_,hl,_⟩ := h hm
    exact prefix_aligned (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long)
      (p := c.out) (Z := X) (Y := Y) hl hn
  have he : Y = X := by
    funext i
    have : i = Fin.last M := Fin.ext (by simp; omega)
    rw [this, hn]
  subst Y
  constructor <;> intro i _ <;> simp

theorem PrefixLines.retain (h : PrefixLines c q a R α μ V e K route θ P Q Y X A)
    (u : Passive.Uniform q a R α μ V c.short c.long K W)
    (hw : AngleReady a R α V c.short c.long K W (q.C*q.F) q.B q.c
      (boundaryCost q.B q.c μ α (q.C*q.F)) 1)
    (he : ∀ j, e j ≤ W) (hclock : c.out = Weights.Phase.outgoing c.short c.long e)
    (hK : 2 ≤ K) (hr : Prepared route K) (hrate : PreparationRate route μ)
    (hband : PreparedBands route c.short c.long e K (M+1) A q.B q.c θ μ)
    (hdet : ∀ i ∈ support (M+1), ∀ j, (A i j).det = 1)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ i : c.Slot, i.future = false →
      route.U (c.slotLabel i) (introEdge (c.slotLabel i)) = ofPairOp (P (c.m.kind i.edge) i.pair))
    (hf : ∀ i : c.Slot, i.future = true →
      route.U (c.slotLabel i) (removeEdge (c.slotLabel i)+1) = ofPairOp (Q (c.m.kind i.edge) i.pair)) :
    RetainedLines c.m I P Q (c.bandProducts e K A) Y
      (radius a R V c.short c.long c.out) (c.trialWeight a R α V K) := by
  intro b hb
  obtain ⟨U,ht,hT,hlines,hc⟩ := h (by omega)
  have hμ : α < 4*μ := by linarith only [u.decay,u.positive]
  refine ⟨_,c.previous_det (K := K) (e := e) hT (b.predecessor hb),
    (b.predecessor hb).line_mem hlines,?_⟩
  exact c.retained_angles hw he hclock.symm hK hr q.hB q.hc (mul_nonneg q.hC q.hF)
    u.damping.alpha hμ hrate ht hband hT hdet hl hq hp hf hc b hb

end PacketSystem

end Kirchhoff.Unified.Stage.Restore.Clock
