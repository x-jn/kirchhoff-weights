module

public import Damping.TransferTime
public import Damping.TransferChart
public import Unified.RestoreSteps
public import Kirchhoff.Cascade.EdgeSampling

@[expose] public section

/-!
# A common time window on the trial box
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Cascade.EdgeTypes Kirchhoff.Weights.Inverse
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage.Restore
open Set Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)}

def timer (cl : Clock Bool p M) (Z : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) (b : Values p) (u : ℕ) :=
  (calendar cl Z hf b u).time (β,E)

variable (cl : Clock Bool p M)

theorem calendar_receiver (Z : Four m P) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (b : Values p) {u : ℕ} (hu : u < cl.N) :
    let w := calendar cl Z hf b u
    w.place w.exit = cl.omitted (u+1) := by
  obtain ⟨e,i,k,rfl,hk⟩ := cl.locate hu
  dsimp only
  rw [calendar_at cl hf Z b e hk,read_exit cl Z hf b e hk,← cl.stamp_succ e hk]
  exact cl.axis_omit e k

variable (hf : ∀ u, (P u).b.frame = CutFrame.frame u)

theorem timer_lip (hc : Calibrated Z δ D C T J)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ) (u : ℕ)
    {q : ℝ × ℝ} (hq : q ∈ closedBall (β,E) δ) :
    |(calendar cl Z hf b u).time q - timer cl Z hf b u| ≤ J * dist q (β,E) := by
  let k := Kirchhoff.Cascade.EdgeTypes.atIndex p cl.tag (cl.owner u)
  exact fromCut_lip (hc.time (EdgeTypes.phase k)) (hz (cl.owner u/4))
    (Kirchhoff.Unified.Stage.Restore.physical p cl.tag (cl.owner u)) (edgeSign_unit k)
    (edgeSign_first k false) (edgeSign_first k true) (frame_norm P hf _)
    (stamp cl.short cl.long cl.out (cl.owner u) u) hq (mem_closedBall_self hc.room.positive.le)

theorem timer_at (h : Room Z δ D) (ha : 0 < a)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1) :
    let j := cl.m.kind e
    timer cl Z hf b (cl.stamp e i) =
      cutTime (signedCut P j) (EdgeSampling.base β E a f g b j) (signedPath P b hf j) i.val := by
  let j := atIndex p cl.tag e.val
  dsimp only
  rw [timer,calendar_at cl hf Z b e hk]
  change _ = cutTime (signedCut P j) ((β,E),EdgeTypes.freq a f g b j)
    (signedPath P b hf j) i.val
  rw [← branch_initial h ha hf hz j,frequency_eq ha]
  dsimp only [j]
  rw [quad_index]
  rfl

theorem timer_eq {τ : ℕ → ℝ} (h : Room Z δ D) (ha : 0 < a)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (ht : ∀ e (i k : cl.Time e), k.val = i.val+1 →
      let j := cl.m.kind e
      τ (cl.stamp e i) =
        cutTime (signedCut P j) (EdgeSampling.base β E a f g b j) (signedPath P b hf j) i.val) :
    ∀ u < cl.N, τ u = timer cl Z hf b u := by
  intro u hu
  obtain ⟨e,i,k,rfl,hk⟩ := cl.locate hu
  exact (ht e i k hk).trans (timer_at cl hf h ha hz e hk).symm

end Damping.Transfer.Modal

