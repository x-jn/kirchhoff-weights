module

public import Unified.SelectQuad
public import Unified.FactorsCell
public import Weights.CutCommon

@[expose] public section

/-!
# The outgoing model on the physical reference orbits

Only the four continued orbits of the active construction are used.
The evaluation point moves to the chosen nominal frequencies, but
the continued functions themselves are unchanged. Every passive
label on one edge therefore sees the same reference trajectory.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Cascade.MarkTemplates Cascade.Factors
open Weights.CutReference Weights.Coupled Metric Set Modal.Mark
open scoped BoundedContinuousFunction

variable {a f g β E lo hi δ D : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ} {P : CutAssembly.System a f g β E y T}
    {m : MovingMarks β E B V y T} {X : Four m P} {p K : ℕ} [NeZero p] {z : Param p}

/-- All labels use the very same chart functions. Only the frequency
argument of the spectator varies between labels. -/
def models (X : Four m P) : Models := fun e =>
  outCell (P e.1).b (X e.1).x (m.left (P e.1) (nominalRates a f g e.1))

/-- The center equalities of the chronological physical matrices,
as supplied by the prepared itinerary. -/
def Nominal (P : CutAssembly.System a f g β E y T) (e : EdgeData) (ρ : ℝ)
    (d : HalfStay.Data) : Prop :=
  let v := Cut.params β E (active e)
  ∀ (x : MovingMarks.Base e.1 → ℤ →ᵇ CutAssembly.Chart e.1)
    (l : MovingMarks.Base e.1 → CutAssembly.Chart e.1),
    x v = (P e.1).x (active e) →
    l v = Cut.markedLeft a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e) →
    let F := outCell (P e.1).b x l v.2 ρ
    F.period v.1 = d.U ∧ (∀ n, F.arc n v.1 = adjugate (d.A n)) ∧
      F.flight v.1 = d.flight

theorem reference_cell (H : Room X δ D) {e : EdgeData} {ρ : ℝ} {d : HalfStay.Data}
    (he : ∃ (j : Fin 4) (u : Profile.Quad), u ∈ closedBall (1 : Profile.Quad) δ ∧
      e = Profile.template a f g j u)
    (hn : Nominal P e ρ d) :
    ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      OnTemplate (models X) (β,E) (e,ρ,d) R C q := by
  obtain ⟨j,v,hv,rfl⟩ := he
  obtain ⟨_,hx,hl,_⟩ := H.slice j v hv
  obtain ⟨hU,hA,hF⟩ := hn (X j).x (m.left (P j) (nominalRates a f g j)) hx hl
  have hd := half_pos (X j).radius
  have hp := H.recenter_subset j hv (mem_closedBall_self hd.le)
  have hc := (X j).continued _ hp
  obtain ⟨R,C,hR,hC,h⟩ := out_controlled (D := d) (ρ := ρ) hc
    (H.recenter j hv) hd (X j).rate (X j).bound hU hA hF
  exact ⟨R,C,Real.exp (-(X j).μ),hR,hC,(Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (X j).rate),h⟩

/-- Uniform one-step estimates for every retained label and edge, on
the fixed models of the actual common continuation. -/
theorem reference_band (H : Room X δ D) (hz : Chosen (piecesOf P) a f g lo hi K z)
    (hb : CutBox P V lo hi) (hs : Icc lo hi ⊆ closedBall 1 δ) :
    ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ i M, M ∈ bands K i →
        OnTemplate (models X) (β,E)
          (datum (itinerary P (factors z)) a f g (factors z) M i) R C q := by
  have ha := zero_lt_one.trans hz.grows
  refine uniform_band (prepared hz) ha ?_
  intro i M _
  exact reference_cell H ⟨_,_,factor_ball H.positive.le hz.box_mem hs (M/4),
    Profile.edge_eq ha f g (factors z) M⟩
    (out_nominal hz (hb.edge ha hz.box_mem M).1 i)

end Kirchhoff.Unified.Select
