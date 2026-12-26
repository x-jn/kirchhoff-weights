module

public import Unified.InverseBandsClock
public import Unified.StageCommonSlot

@[expose] public section

/-!
# Removal and introduction lines of the previous physical solution

All angle comparisons use the same one-step experiments as the
passive estimates. In particular the old trajectory is allowed to
end earlier than the trial trajectory on a future band.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Weights.Inverse Weights.Phase
open Damping.Transfer.Modal (Trace)

namespace Passive.PreparedTrial

variable {q : Passive.Constants} {a R α μ : ℝ} {V S H : ℕ → ℝ} {e : ℕ → ℕ}
    {K W N : ℕ} {F : Trace Label} {A : Label → ℕ → Op} {r : HalfStay.Route}
    (u : Passive.PreparedTrial q a R α μ V S H e K W N F A r)

include u in
theorem unit_det (i : Label) (hi : i ∈ Restore.support N) (j : ℕ) :
    (A i j).det = 1 := by
  have hm := Restore.mem_support.mp hi
  rw [u.reduced i hm]
  exact u.trial.det u.constants u.uniform.damping.toReady.toSchedule u.budget (u.bounds i hm) j

theorem bands_le {θ : ℝ} (hθ : u.t ≤ θ) : PreparedBands r S H e K N A q.B q.c θ μ := by
  intro i
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := u.bands i
  refine ⟨⟨?_,?_⟩,h₃⟩
  · intro hi v hv hm
    obtain ⟨hs,hp,he⟩ := h₁ hi v hv hm
    exact ⟨hs,hp,he.trans hθ⟩
  · intro hi v hv hm
    obtain ⟨hs,hp,he⟩ := h₂ hi v hv hm
    exact ⟨hs,hp,he.trans hθ⟩

end Passive.PreparedTrial

namespace Restore.Clock

open Cascade.EdgeTypes

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ L J E : ℝ}
    {e : ℕ → ℕ} {F G : Trace Label} {T U : Label → ℕ → Op} {r : HalfStay.Route}
    {P Q : Periods (EdgeTypes.S (p := p) (σ := σ))}

theorem common_steps (h : Schedule a R V c.short c.long)
    (hm : Loss.Moments a R α L c.short) (hg : Passive.Gains a L q.F q.C J E K)
    (harc : ∀ b : c.Slot, b.markIndex < M → c.OldArcs a R α L J E V K F G U T b) :
    c.CommonSteps e K a R α (q.C*q.F) V T U := by
  intro b hb j hj i _ hn
  rw [norm_sub_rev,mul_assoc]
  exact (harc b hb _ hj).near h hm hg (h.weight_pos ..).le q.hF hn

theorem previous_det (hT : ∀ i ∈ support M, ∀ j, (T i j).det = 1)
    (b : c.previous.Slot) :
    (b.product (c.previous.bandProducts e K T)).det = 1 := by
  have h := hT _ (c.previous.slotLabel_mem b)
  cases hs : b.future with
  | false =>
    rw [c.previous.bandProducts_past e K T b hs]
    exact segment_det_one h _ _
  | true =>
    rw [c.previous.bandProducts_future e K T b hs]
    exact (det_adjugate _).trans (segment_det_one h _ _)

theorem retained_lines
    (t : Passive.PreparedTrial q a R α μ V c.short c.long e K W M G T r)
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F U r)
    (hw : AngleReady a R α V c.short c.long K W (q.C*q.F) q.B q.c
      (boundaryCost q.B q.c μ α (q.C*q.F)) 1)
    (hc : c.out = Weights.Phase.outgoing c.short c.long e)
    (hm : Loss.Moments a R α L c.short) (hg : Passive.Gains a L q.F q.C J E K)
    (hl : ∀ k j, Block (P k j)) (hq : ∀ k j, Block (Q k j))
    (hp : ∀ b : c.Slot, b.future = false →
      r.U (c.slotLabel b) (introEdge (c.slotLabel b)) = ofPairOp (P (c.m.kind b.edge) b.pair))
    (hf : ∀ b : c.Slot, b.future = true →
      r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1) = ofPairOp (Q (c.m.kind b.edge) b.pair))
    (harc : ∀ b : c.Slot, b.markIndex < M → c.OldArcs a R α L J E V K F G U T b)
    {Y : c.State} {Z : c.previous.State}
    (hon : OnLines c.previous.m I P Q (c.previous.bandProducts e K T) Z
      (fun j : Fin M => Y j.castSucc)) :
    RetainedLines c.m I P Q (c.bandProducts e K U) Y
      (radius a R V c.short c.long c.out) (weight a R α V c.short c.long c.out K M) := by
  intro b hb
  have hμ : α < 4*μ := by linarith only [u.uniform.decay,u.uniform.positive]

  refine ⟨_,c.previous_det (K := K) (e := e) t.unit_det (b.predecessor hb),
    (b.predecessor hb).line_mem hon,?_⟩
  exact c.retained_angles hw u.extra hc.symm u.width.large u.prepared q.hB q.hc
    (mul_nonneg q.hC q.hF) u.uniform.damping.alpha hμ u.rate
    (t.bands_le (le_max_left t.t u.t)) (u.bands_le (le_max_right t.t u.t))
    t.unit_det u.unit_det hl hq hp hf (c.common_steps hw.toSchedule hm hg harc) b hb

end Restore.Clock
end Kirchhoff.Unified.Stage
