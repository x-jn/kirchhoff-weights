module

public import Damping.SparseObserved
public import Damping.SparseRestore
public import Unified.RestoreChain

@[expose] public section

/-!
# Past data on the chain recovered from the nonlinear fixed point

The reduced path in the observations is computed from the full arc
coefficient, its actual stopping time and its damping. The same path
is used to compute the line projection in the finite system.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase Kirchhoff.Weights.Inverse
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive
open Kirchhoff.Unified.Stage.Restore
open Real

variable {σ : Type} {p M K W : ℕ} [NeZero p] (cl : Clock σ p M)
    {b : cl.Box} {left right : Periods (S (p := p) (σ := σ))}
    {T : b.box → Bands cl.m S} {X : b.box → cl.State}
    {Y : b.box → Run} {t : b.box}
    {β R a A₀ A B c d μ η θ ε : ℝ}
    {ω g : Label → ℝ} {sign : ℕ → ℝ} {r : HalfStay.Route}

abbrev reducedPath (a R β : ℝ) (ω g : Label → ℝ) (y : Run) :=
  cl.reduced a R β ω (fun i => Real.sqrt β * g i) y

/-- Inputs are statements about the physical full return path and the
period data, before applying any bound at time zero. -/
structure ObservedRun (a R β : ℝ) (ω g : Label → ℝ) (y : Run)
    (P : Periods (S (p := p) (σ := σ))) (T : Bands cl.m S)
    (r : HalfStay.Route) (K : ℕ) (A₀ A d μ η ε : ℝ) : Prop where
  returns : Observations r cl.short cl.long (excess cl.short cl.long cl.out) K M
    (reducedPath cl a R β ω g y) A₀ ε μ
  passed : RoutePass r cl.short cl.long (excess cl.short cl.long cl.out)
    (reducedPath cl a R β ω g y) K M η
  duration : ∀ j < cl.N, y.D j ≤ d
  period : ∀ z : cl.Slot, z.future = false →
    r.U (cl.slotLabel z) (introEdge (cl.slotLabel z)) =
      ofPairOp (P (cl.m.kind z.edge) z.pair)
  product : ∀ z : cl.Slot, z.future = false →
    z.product T = travel (reducedPath cl a R β ω g y (cl.slotLabel z))
      (pastStart cl.short cl.long (excess cl.short cl.long cl.out) K (cl.slotLabel z)) z.inner
  far : ∀ z : cl.Slot, z.future = false → cl.slotLabel z ≠ (1,.F) →
    ProductBound (reducedPath cl a R β ω g y (cl.slotLabel z)) 0
      (pastStart cl.short cl.long (excess cl.short cl.long cl.out) K (cl.slotLabel z))
      (A * exp (μ/4/64 * cl.long ((cl.slotLabel z).1-1)))

/-- This is the actual chain of the recovery theorem. The active and
passive equations, duration and energy readouts remain available. -/
theorem recover_with_incoming
    (h : b.Solves left right (fun u => cl.activeOut (Y u)) X T
      (fun u => cl.transfer a R β ω (fun i => Real.sqrt β * g i) (Y u))
      (fun u => cl.exponentAt a R (fun i => Real.sqrt β * g i) (Y u))
      (fun u => cl.cost a R (fun i => Real.sqrt β * g i) (Y u)) t)
    (hstart : cl.Launched a R β ω (fun i => Real.sqrt β * g i) sign t.val (Y t))
    (hstop : cl.Stopped a R ω sign (Y t))
    (ha : 0 < a) (hR : 0 < R) (hω : ∀ l ∈ support M, 0 < ω l)
    (hsign : |sign 0| = 1) (hm : 0 ≤ cl.margin β t.val 0)
    (hl : ∀ k j, Block (left k j)) (hr : ∀ k j, Block (right k j))
    (hp : Allowed cl.short cl.long W cl.out)
    (hK : 2 ≤ K) (hprep : Prepared r K) (hrate : PreparationRate r μ) (hμ : 0 ≤ μ)
    (ht : LineTest r K A₀ η B c θ ε)
    (ho : ObservedRun cl a R β ω g (Y t) left (T t) r K A₀ A d μ η ε) :
    ∃ C : Join.Chain β ω (fun i => Real.sqrt β * g i) cl.N,
      C.I = support M ∧ C.x = (Y t).x ∧ C.v = (Y t).v ∧ C.D = (Y t).D ∧
      C.L = cl.unit a R ∧ t.val.2.2 = energyUpdate b.E C.paid cl.N ∧
      (∀ s < cl.N, C.level s 0 = cl.energyAt t.val s ∧
        C.level s (C.D s) = cl.energyAt t.val (s+1) ∧
        ∀ l ∈ support M, (C.x s l 0,C.v s l 0) = cl.state β sign t.val s l ∧
          (C.x s l (C.D s),C.v s l (C.D s)) = cl.state β sign t.val (s+1) l) ∧
      ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → i ∈ C.I →
        ChainIncoming C i (g i) a R A B c d μ cl.short cl.long W := by
  obtain ⟨C,hI,hx,hv,hD,hL,hE,hread⟩ :=
    Clock.recover (c := cl) (A := Y) h hstart hstop ha hR hω hsign hm
  refine ⟨C,hI,hx,hv,hD,hL,hE,hread,?_⟩
  refine chainIncoming_of_clock cl (sign := sign) (en := cl.energyAt t.val) h hl hr
    (by rw [hI]) ?_ hp ?_ ?_
  · intro j hj l hl'
    rw [hI] at hl' ⊢
    exact ((hread j hj).2.2 l hl').1
  · intro z _ j _
    rw [hD,cl.exponent_eq]
  · intro z hz hne
    obtain ⟨G,hst,ht',he⟩ := observed_past_slot cl z hz hne hp hK hrate hμ ht
      ho.returns ho.passed (z.vector_unit hl hr)
      (past_slot_inner cl z hz hK hprep hl (ho.period z hz)) ho.duration (ho.far z hz hne)
    rw [hD]
    exact ⟨_,G,hst,ho.product z hz,ht',he⟩

end Damping.Sparse
