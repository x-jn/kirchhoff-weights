module

public import Weights.PhaseData
public import Unified.RestorePast

@[expose] public section

/-!
# Tracking a solved path with the same constants as the passive box

The excess return count and all expanding roots are given explicitly.
In particular the tracked model has no choice of a new divisor or of
a different speed at which to accumulate damping.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Kirchhoff.Unified.Stage.Restore
open Real

variable {σ : Type} {p M K W : ℕ} [NeZero p] {cl : Clock σ p M}
    {left right : Periods (S (p := p) (σ := σ))}
    {T : Bands cl.m S} {q : Constants} {V D : ℕ → ℝ} {e : ℕ → ℕ}
    {β R a α μ θ : ℝ} {g : Label → ℝ} {F : Label → ℕ → Op} {r : HalfStay.Route}

/-- The tracked path used by the direct initial-value estimate, at the
identical physical parameters and time indices. -/
theorem tracked_of_prepared
    (u : Uniform q a R α μ V cl.short cl.long K W)
    (hp : Allowed cl.short cl.long W cl.out)
    (he : outgoing cl.short cl.long e = cl.out)
    (hβ : β ≤ 1) (hg : ∀ i ∈ support M, 0 ≤ g i ∧ 1 + g i ≤ V i.1)
    (hl : ∀ k j, Block (left k j)) (hr : ∀ k j, Block (right k j))
    (hK : 2 ≤ K) (hprep : Prepared r K) (hrate : PreparationRate r μ)
    (ht : PreparedBands r cl.short cl.long e K M F q.B q.c θ μ)
    (hd : ∀ i ∈ support M, ∀ j, (F i j).det = 1) (hdur : ∀ j < cl.N, D j ≤ q.d)
    (hperiod : ∀ z : cl.Slot, z.future = false →
      r.U (cl.slotLabel z) (introEdge (cl.slotLabel z)) =
        ofPairOp (left (cl.m.kind z.edge) z.pair))
    (hprod : ∀ z : cl.Slot, z.future = false →
      z.product T = travel (F (cl.slotLabel z))
        (pastStart cl.short cl.long e K (cl.slotLabel z)) z.inner)
    (hfar : ∀ i ∈ support M, ProductBound (F i) 0 (pastStart cl.short cl.long e K i)
      (q.A * Real.exp (α/64 * cl.long (i.1-1)))) :
    cl.TrackedPast q a R α μ V K W r left right T (fun z => F (cl.slotLabel z))
      (fun z => exponent a R β (g (cl.slotLabel z)) cl.short cl.long cl.out D) := by
  intro z hz _
  have hm := cl.slotLabel_mem z
  have hi : 1 ≤ (cl.slotLabel z).1 := by rw [(cl.slotLabel_intro z hz).1]; omega
  have hclock := u.clock hp hβ (hg _ hm).1 (hg _ hm).2
  have hend : pastStop cl.short cl.long e (cl.slotLabel z) = z.inner := by
    rw [pastStop,common_middle,he,cl.past_inner z hz]
  have hv : HalfStay.Endpoint (r.U (cl.slotLabel z) (introEdge (cl.slotLabel z)))
      .past (z.vector left right) := by
    rw [hperiod z hz,Slot.vector,ite_eq_right (by simp [hz])]
    exact ((hl _ _).endpoint .past).2.2
  have hstop : pastStop cl.short cl.long e (cl.slotLabel z) < cl.N := by
    rw [pastStop,common_middle,he]
    exact cl.strict (mem_support.mp hm)
  have hdata := (ht.past_data hprep hK hi (mem_support.mp hm).le hrate u.positive.le
    (z.vector_unit hl hr) hv (hd _ hm) (fun j hj => hdur j (hj.trans hstop)) (hfar _ hm)).1
  have htrack := (ht _).2.1 (mem_support.mp hm).le
  rw [hend] at hdata htrack
  exact ⟨e,D,divisors r cl.short cl.long e F (cl.slotLabel z),β,g (cl.slotLabel z),he,
    hclock,rfl,hprod z hz,hdata,fun _ => divisors_one ..,htrack⟩

end Damping.Sparse
