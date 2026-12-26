module

public import Unified.InverseTable
public import Unified.BootstrapSigned
public import Weights.InverseBranch

@[expose] public section

/-!
# Moving signed references on the actual chronological schedule

The nominal values in this table are exactly those used by the
weighted inverse. No new choices are made along the finite prefix.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Cascade.Factors
open Cascade.MarkTemplates Weights.Inverse Weights.CutReference
open Metric
open scoped BoundedContinuousFunction

variable {p M : ℕ} [NeZero p] {a f g β E δ D α : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {L : Layout (K p Bool) (Fin M)}

def signedTable (L : Layout (K p Bool) (Fin M)) (b : Values p) (X : Four m P)
    (hf : ∀ u, (P u).b.frame = CutFrame.frame u) : Bootstrap.Reference L S (ℝ × ℝ) :=
  table (ι := Axis) (r := EdgeTypes.r) L (EdgeTypes.freq a f g b) (signedReference X hf)

theorem mark_support (m : MovingMarks β E B V y T)
    (P : CutAssembly.System a f g β E y T) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (b : Values p) (k : K p Bool) :
    SupportedEnds (signedLeft m P k) (signedRight m P k) (Wiring.external I k)
      ((β,E),EdgeTypes.freq a f g b k) δ := by
  intro q _ j hj
  have hne : j ≠ I k := by
    rintro rfl
    simp [Wiring.external_internal] at hj
  rw [signedLeft_eq,signedRight_eq m P hf]
  exact ⟨included_external _ hne,included_external _ hne⟩

theorem mark_match (m : MovingMarks β E B V y T)
    (P : CutAssembly.System a f g β E y T) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (b : Values p) (ha : 0 < a) (hs : ∀ u d, signs P u d 0 = 1)
    (hk : ∀ e, L.kind e = atIndex p (tags (signs P)) e.val) :
    commonEnds (ι := Axis) (r := EdgeTypes.r) L I (EdgeTypes.freq a f g b) (signedLeft m P) (signedRight m P)
      (β,E) δ := by
  intro e e' he q _
  rw [signedRight_eq m P hf,signedLeft_eq,included_internal,included_internal]
  rw [hk,hk,he]
  exact congrArg (fun w : Point => w.2 free) (moving_join m P b ha hs e.val q)

variable (h : Room X δ D) (ha : 0 < a) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) δ)

include h ha hb

theorem signed_estimates (hs : ∀ u d, signs P u d 0 = 1)
    (hk : ∀ e, L.kind e = atIndex p (tags (signs P)) e.val) (hα : α ≤ δ) :
    Bootstrap.Regular (signedTable L b X hf) I α D (closedBall (β,E) δ) ∧
    Bootstrap.ExternalSize (signedTable L b X hf) I δ D (closedBall (β,E) δ) ∧
    Bootstrap.CommonMark (signedTable L b X hf) I δ D (closedBall (β,E) δ) :=
  table_estimates (ι := Axis) (r := EdgeTypes.r) L (branch_control h ha hf hb) (mark_support m P hf b)
    (mark_match m P hf b ha hs hk) h.bound.le hα

theorem signed_nominal (L : Layout (K p Bool) (Fin M)) (e : Fin M) (i : Times L e) :
    signedTable L b X hf e i (β,E) = signedPath P b hf (L.kind e) i.val :=
  congrArg (fun z : ℤ →ᵇ Modal.Mark.Coords (EdgeTypes.r (L.kind e)) => z i.val) (branch_initial h ha hf hb (L.kind e))

theorem signed_orbit (L : Layout (K p Bool) (Fin M)) (e : Fin M) (i i' : Times L e)
    (hi : i'.val = i.val+1) (q : ℝ × ℝ) (hq : q ∈ closedBall (β,E) δ) :
    (signedCut P (L.kind e)).F (q,EdgeTypes.freq a f g b (L.kind e)) i.val
      (signedTable L b X hf e i q) = signedTable L b X hf e i' q := by
  unfold signedTable table
  rw [hi]
  exact ((branch_continued h ha hf hb (L.kind e) q hq).step i.val).symm

theorem signed_stops {Y O : L.States S} {w : Fin M → ℤ → ℝ} {A : ℝ}
    {q : Bootstrap.Parameters L (ℝ × ℝ)} (hq : ∀ e i, q e i ∈ closedBall (β,E) δ)
    (ht : ∀ e (i i' : Times L e), i'.val = i.val+1 →
      OutputComparison (Profile.weight α (Wiring.external I (L.kind e)) i.val)
        (Y e i) (O e i)
        ((signedCut P (L.kind e)).F (q e i,EdgeTypes.freq a f g b (L.kind e)) i.val (Y e i))
        (w e i.val * A)) :
    Bootstrap.Stops a β E f g b (signedCut P) (signedPath P b hf)
      (signedTable L b X hf) q Y O w α A :=
  ⟨signed_nominal h ha hf hb L,fun e i i' hi => signed_orbit h ha hf hb L e i i' hi _ (hq e i),ht⟩

end Kirchhoff.Unified.Stage
