module

public import Unified.SelectReference
public import Unified.SelectDirection
public import Unified.FactorsPair

@[expose] public section

/-!
# The physical pair of half-stays

For each label the same continued orbit is sampled on both sides
of the cut, with the flight at its native index zero. The finite
reduction retains both one-step bounds at the same constants.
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
def targetModels (X : Four m P) : Models := fun e =>
  inCell (P e.1).b (X e.1).x (m.right (P e.1) (nominalRates a f g e.1))

/-- The center equalities of the chronological physical matrices,
as supplied by the prepared itinerary. -/
def TargetNominal (P : CutAssembly.System a f g β E y T) (e : EdgeData) (ρ : ℝ)
    (d : HalfStay.Data) : Prop :=
  let v := Cut.params β E (active e)
  ∀ (x : MovingMarks.Base e.1 → ℤ →ᵇ CutAssembly.Chart e.1)
    (l : MovingMarks.Base e.1 → CutAssembly.Chart e.1),
    x v = (P e.1).x (active e) →
    l v = (P e.1).b.markedRight a e.1 (CutAssembly.pair e.1) y (P e.1).v (active e) →
    let F := inCell (P e.1).b x l v.2 ρ
    F.period v.1 = d.U ∧ (∀ n, F.arc n v.1 = d.A n) ∧
      F.flight v.1 = d.flight

theorem reference_target (H : Room X δ D) {e : EdgeData} {ρ : ℝ} {d : HalfStay.Data}
    (he : ∃ (j : Fin 4) (u : Profile.Quad), u ∈ closedBall (1 : Profile.Quad) δ ∧
      e = Profile.template a f g j u)
    (hn : TargetNominal P e ρ d) (hi : ¬d.out) :
    ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      OnTarget (targetModels X) (β,E) (e,ρ,d) R C q := by
  obtain ⟨j,v,hv,rfl⟩ := he
  obtain ⟨_,hx,_,hl⟩ := H.slice j v hv
  obtain ⟨hU,hA,hF⟩ := hn (X j).x (m.right (P j) (nominalRates a f g j)) hx hl
  have hd := half_pos (X j).radius
  have hp := H.recenter_subset j hv (mem_closedBall_self hd.le)
  have hc := (X j).continued _ hp
  obtain ⟨R,C,hR,hC,h⟩ := in_controlled (D := d) (ρ := ρ) hc
    (H.recenter j hv) hd (X j).rate (X j).bound hU hA hF hi
  exact ⟨R,C,Real.exp (-(X j).μ),hR,hC,(Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (X j).rate),h⟩

theorem reference_both (H : Room X δ D) (hz : Chosen (piecesOf P) a f g lo hi K z)
    (hb : CutBox P V lo hi) (hs : Icc lo hi ⊆ closedBall 1 δ) :
    ∃ R C q : ℝ, 0 < R ∧ 0 < C ∧ 0 ≤ q ∧ q < 1 ∧
      Both (itinerary P (factors z)) K (models X) (targetModels X) (β,E)
        a f g (factors z) R C q := by
  have ha := zero_lt_one.trans hz.grows
  refine combine_both (prepared hz) ha (reference_band H hz hb hs) ?_
  intro i M _
  exact reference_target H ⟨_,_,factor_ball H.positive.le hz.box_mem hs (M/4),
    Profile.edge_eq ha f g (factors z) M⟩
    (in_nominal hz (hb.edge ha hz.box_mem M).1 i)
    (by change ¬ (2*M+1)%2 = 0; omega)

end Kirchhoff.Unified.Select
