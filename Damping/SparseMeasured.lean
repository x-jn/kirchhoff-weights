module

public import Damping.SparseProductsClose
public import Unified.RestorePast
public import Unified.StageBands
public import Damping.SparseTrace

@[expose] public section

/-!
# The common prepared trial at the matching nodes

The same package used in the passive box supplies the exact incoming
products, the estimates of the two boundary angles, the signed roots
and the damped chronological equations.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Directions
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] {cl : Clock σ p M}
    {P Q : Periods (S (p := p) (σ := σ))}
    {F : Trace Label} {q : Constants} {V : ℕ → ℝ} {e : ℕ → ℕ}
    {R a α μ : ℝ} {T : Label → ℕ → Op} {r : HalfStay.Route}

theorem tracked_of_measured
    (u : PreparedTrial q a R α μ V cl.short cl.long e K W M F T r)
    (he : outgoing cl.short cl.long e = cl.out)
    (hl : ∀ k j, Block (P k j))
    (hp : ∀ b : cl.Slot, b.future = false →
      r.U (cl.slotLabel b) (introEdge (cl.slotLabel b)) =
        ofPairOp (P (cl.m.kind b.edge) b.pair)) :
    cl.TrackedPast q a R α μ V K W r P Q (cl.bandProducts e K T)
      (fun b => T (cl.slotLabel b))
      (fun b => exponent a R F.base (F.friction (F.frequency (cl.slotLabel b)))
        cl.short cl.long cl.out F.duration) := by
  intro b hb _
  have hm := mem_support.mp (cl.slotLabel_mem b)
  have hi : 1 ≤ (cl.slotLabel b).1 := by rw [(cl.slotLabel_intro b hb).1]; omega
  have hclock := u.clock hm
  rw [he] at hclock
  have hend : pastStop cl.short cl.long e (cl.slotLabel b) = b.inner := by
    rw [pastStop,common_middle,he,cl.past_inner b hb]
  obtain ⟨hv,hv'⟩ := cl.slot_past_endpoint (Q := Q) (r := r) b hb hl (hp b hb)
  have hdata := (u.past hm hi hv hv').1
  have htrack := (u.bands _).2.1 hm.le
  rw [hend] at hdata htrack
  refine ⟨e,F.duration,divisors r cl.short cl.long e T (cl.slotLabel b),
    F.base,F.friction (F.frequency (cl.slotLabel b)),he,hclock,rfl,?_,hdata,
    fun _ => divisors_one ..,htrack⟩
  rw [cl.bandProducts_past e K T b hb,pastProduct,hend]

theorem close_of_measured
    (u : PreparedTrial q a R α μ V cl.short cl.long e K W M F T r)
    (ht : 0 ≤ u.t) (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (hp : ∀ b : cl.Slot, b.future = false →
      r.U (cl.slotLabel b) (introEdge (cl.slotLabel b)) =
        ofPairOp (P (cl.m.kind b.edge) b.pair))
    (hf : ∀ b : cl.Slot, b.future = true →
      r.U (cl.slotLabel b) (removeEdge (cl.slotLabel b)+1) =
        ofPairOp (Q (cl.m.kind b.edge) b.pair)) :
    BandsClose cl.m P Q (cl.bandProducts e K T) u.t := by
  apply cl.bandProducts_close u.prepared u.width.large ht u.bands _ hl hr hp hf
  intro i hi
  rw [u.reduced i (mem_support.mp hi)]
  exact u.trial.det u.constants u.uniform.damping.toReady.toSchedule u.budget
    (u.bounds i (mem_support.mp hi))

end Damping.Sparse
