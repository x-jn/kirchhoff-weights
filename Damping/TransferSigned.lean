module

public import Damping.TransferFactory
public import Damping.TransferRoutes

@[expose] public section

/-!
# Signed rows have the native coefficient

The signed rows at actual readings are used both for the elementary
comparison and for the geometric tails. The output of the latter
therefore applies to exactly the former coefficient.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Old
open Set Metric Finset

theorem state_launch {κ : Type} [Fintype κ] [DecidableEq κ] {i k : κ}
    (b : Cut i k) (p : Cut.Base κ)
    (x : BoundedContinuousFunction ℤ (Kirchhoff.Modal.Mark.Coords i)) (n : ℤ) :
    cutState b p x n = launch b (Cut.tag n) (p,x n) := by
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · rw [cutState,ite_eq_right (by omega),Cut.tag_left hn]
    rfl
  · rfl
  · rw [cutState,ite_eq_left hn,Cut.tag_right hn]
    rfl

variable {ι : Type*} {Q : Set (ℝ × ℝ)}
variable {a f g β E D δ : ℝ} {V : Set Key} {B : Fin 4 → MarkTemplates.Return}
    {y : Key → MarkTemplates.Pair} {L : Key → ℝ} {m : MovingMarks β E B V y L}
    {P : CutAssembly.System a f g β E y L} {Z : Four m P}
    {F : Trace ι} {rows : ℕ → Row ι} {q t : ℕ → Q} {x v : ℕ → ℝ} {u : ℕ}

theorem fromCut_signed (h : Room Z δ D) (hq : Q ⊆ closedBall (β,E) δ)
    (d : Fin 4) {z : Profile.Quad} (hz : z ∈ closedBall 1 δ)
    (j : Fin (modes d) ↪ ι) {e : Fin (modes d) → ℝ}
    (he : ∀ i, e i ^ 2 = 1) (hl : e (CutFrame.r d) = 1) (hu : e (CutFrame.k d) = 1)
    (hf : ∀ w, ‖(P d).b.frame w‖ = ‖w‖) (n : ℤ) (ha : F.active u = univ.map j)
    (hw : rows u = fromCut Z d z j he hl hu hf n) :
    let p := ((q u).val,rates a f g d z)
    Signed F (guide rows q t x v δ) u (P d).b (Cut.tag n) (p,(Z d).x p n) := by
  intro p
  have hi : p ∈ inputs a f g β E d δ := ⟨((q u).val,z),⟨hq (q u).property,hz⟩,rfl⟩
  have ho := ((Z d).continued p (inputs_inside h d hi)).toOrbit
  refine ⟨rfl,?_,j,e,ha,?_,he,?_⟩
  · simp only [guide,hw]
    exact (P d).b.signed_time_path he hl hu hf p _ n
  · intro i
    simp only [guide,hw]
    exact (fromCut Z d z j he hl hu hf n).rate_at i
  · change View.project j ((rows u).y (q u)) ((rows u).v (q u)) 0 = _
    rw [hw,← state_launch]
    let w := fromCut Z d z j he hl hu hf n
    change View.project w.place (View.pos w.place (w.arc (q u))) (View.vel w.place (w.arc (q u))) 0 = _
    rw [View.project_lift,w.arc_start]
    exact cut_signed ho he hl hu hf n

end Damping.Transfer.Modal

