module

public import Damping.TransferSigned
public import Damping.TransferTime
public import Damping.TransferSchedule
public import Damping.TransferGate

@[expose] public section

/-!
# The signed visit at an arbitrary measured input

This identity concerns a single reference row. It makes no use of
a scalar trace or of any equations on the two adjacent sections.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Set Metric

variable {p M : ℕ} [NeZero p] {a f g β E D δ C T J : ℝ}
    {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P} {b : Values p}
    {Q : Set (ℝ × ℝ)} {cl : Clock Bool p M}

theorem fromCut_close {ι : Type*} (hc : Calibrated Z δ D C T J)
    (hQ : Q ⊆ closedBall (β,E) δ) (q : Q) (d : Fin 4)
    {z : Profile.Quad} (hz : z ∈ closedBall 1 δ)
    (j : Fin (modes d) ↪ ι) {e : Fin (modes d) → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hl : e (CutFrame.r d) = 1) (hu : e (CutFrame.k d) = 1)
    (hf : ∀ v, ‖(P d).b.frame v‖ = ‖v‖) (n : ℤ) {A : Finset ι}
    (ha : A = Finset.univ.map j) :
    let w := fromCut Z d z j he hl hu hf n
    Period.Close (Period.ofPhysical (Arcs.stiffness A q.val.1 (w.y q)) (w.time q))
      (visitPeriod Z d (q.val,rates a f g d z) n) 0 := by
  intro w
  let t := (q.val,rates a f g d z)
  have hi : t ∈ inputs a f g β E d δ := ⟨(q.val,z),⟨hQ q.property,hz⟩,rfl⟩
  have ho := ((Z d).continued t (inputs_inside hc.room d hi)).toOrbit
  have hr := fromCut_regular hc.room hc.margin hQ d hz j he hl hu hf n
  have hh := hr.ideal ha q
  have ht : w.time q = (P d).b.time (Cut.tag n) (t,(Z d).x t n) :=
    (P d).b.signed_time_path he hl hu hf t _ n
  rw [visitPeriod,cut_period]
  change Period.Close _ (modalPeriod q.val.1 t.2
    (launch (P d).b (Cut.tag n) (t,(Z d).x t n)) ((P d).b.time (Cut.tag n) (t,(Z d).x t n))) 0
  rw [← ht]
  refine View.signed_period hh.beta ha (fun i => w.rate_at i) hh.sol he ?_ (hr.hit q).mem
  rw [← state_launch]
  change View.project w.place (View.pos w.place (w.arc q)) (View.vel w.place (w.arc q)) 0 = _
  rw [View.project_lift,w.arc_start]
  exact cut_signed ho he hl hu hf n

open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse

theorem rowAt_close (hc : Calibrated Z δ D C T J)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hQ : Q ⊆ closedBall (β,E) δ) (q : Q)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ) (e : Fin M) (i : cl.Time e) :
    let w := rowAt cl Z hf b e.val i.val
    let d := Fin.ofNat 4 e.val
    Period.Close (Period.ofPhysical (Arcs.stiffness (activeAt e.val) q.val.1 (w.y q)) (w.time q))
      (visitPeriod Z d (q.val,rates a f g d (Profile.factors b (e.val/4))) i.val) 0 := by
  let k := atIndex p cl.tag e.val
  have h := fromCut_close hc hQ q (EdgeTypes.phase k) (hz (e.val/4))
    (Kirchhoff.Unified.Stage.Restore.physical p cl.tag e.val)
    (edgeSign_unit k) (edgeSign_first k false) (edgeSign_first k true)
    (frame_norm P hf _) i.val (physical_map p cl.tag e.val)
  have hp := congrArg (fun d : Fin 4 => visitPeriod Z d
    (q.val,rates a f g d (Profile.factors b (e.val/4))) i.val) (phase_index p cl.tag e.val)
  dsimp only
  rw [← hp]
  exact h

end Damping.Transfer.Modal
