module

public import Weights.InverseSigned
public import Weights.InverseMarks
public import Weights.CutCommon

@[expose] public section

/-!
# Uniform active branches at the selected periodic factors

All bounds are inherited from the four original references. They are
independent of the period of the factors and of the number of edges
on which the branches will subsequently be evaluated.
-/

noncomputable section
namespace Kirchhoff.Weights.Inverse

open Modal Modal.Mark Cascade Cascade.Factors Cascade.MarkTemplates Cascade.EdgeTypes
open CutReference Metric BoundedContinuousFunction

variable {p : ℕ} [NeZero p] {a f g β E δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p}

theorem center_radius (h : Room X δ D) (j : Fin 4) : δ ≤ (X j).d / 2 := by
  have he : dist (β+δ) β = δ := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos h.positive]
  have hq : (β+δ,E) ∈ closedBall (β,E) δ := by
    rw [mem_closedBall,Prod.dist_eq,he,dist_self,max_eq_left h.positive.le]
  have hz := h.inside j _ hq _ (mem_closedBall_self h.positive.le)
  change ((β+δ,E),rates a f g j 1) ∈ closedBall ((β,E),CutReference.nominalRates a f g j)
    ((X j).d / 2) at hz
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,he] at hz
  exact (le_max_left _ _).trans ((le_max_left _ _).trans hz)

def quad (b : Values p) (k : K p Bool) : Profile.Quad :=
  Profile.factors b (k.1.val / 4)

theorem frequency_eq (ha : 0 < a) (f g : ℝ) (b : Values p) (k : K p Bool) :
    EdgeTypes.freq a f g b k = rates a f g (EdgeTypes.phase k) (quad b k) := by
  have he := congrArg Prod.snd (Profile.edge_eq ha f g b k.1.val)
  exact congrArg (β := Axis k → ℝ) (fun w => active (EdgeTypes.phase k,w)) he

def signedReference (X : Four m P) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (k : K p Bool) : Cut.Base (Axis k) → ℤ →ᵇ Coords (r k) :=
  (P (EdgeTypes.phase k)).b.signedPath (edgeSign_unit k) (frame_norm P hf (EdgeTypes.phase k))
    ∘ (X (EdgeTypes.phase k)).x

variable (h : Room X δ D) (ha : 0 < a) (hf : ∀ u, (P u).b.frame = CutFrame.frame u)
    (hb : ∀ n, Profile.factors b n ∈ closedBall (1 : Profile.Quad) δ)

include h ha hb

theorem branch_control (k : K p Bool) :
    TailControl (signedReference X hf k) (signedLeft m P k) (signedRight m P k)
      ((β,E),EdgeTypes.freq a f g b k) δ δ D := by
  rw [frequency_eq ha]
  exact ((h.recenter (EdgeTypes.phase k) (z := quad b k) (hb _)).mono (center_radius h _)
    (h.rates _) (X _).bound.le (h.bounds _).1).signed _ (edgeSign_unit k) (frame_norm P hf _)

theorem branch_initial (k : K p Bool) :
    signedReference X hf k ((β,E),EdgeTypes.freq a f g b k) = signedPath P b hf k := by
  rw [signedReference,Function.comp_apply,signedPath,frequency_eq ha]
  rw [(h.slice (EdgeTypes.phase k) (z := quad b k) (hb _)).2.1]

theorem branch_continued (k : K p Bool) (q : ℝ × ℝ) (hq : q ∈ closedBall (β,E) δ) :
    let w := (q,EdgeTypes.freq a f g b k)
    (signedCut P k).Continued (X (EdgeTypes.phase k)).μ (X (EdgeTypes.phase k)).C
      (X (EdgeTypes.phase k)).K w (signedReference X hf k w)
      (signedLeft m P k w) (signedRight m P k w) := by
  rw [frequency_eq ha]
  let j := EdgeTypes.phase k
  have hx := h.inside j _ hq (quad b k) (hb _)
  have hd := (X j).radius
  have hc := (X j).continued _ (closedBall_subset_closedBall (show (X j).d/2 ≤ (X j).d by
    linarith only [hd]) hx)
  exact hc.signed (edgeSign_unit k) (edgeSign_first k false) (edgeSign_first k true)
    (frame_norm P hf _)

end Kirchhoff.Weights.Inverse
