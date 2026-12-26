module

public import Damping.FrictionRegularity
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

/-!
# The operator and the law in the constant friction example

The graph formulation of the string powers is exactly the graph of a
densely defined self-adjoint partial linear map. For exponent one the
graph is the closure of the classical Dirichlet differential operator.
The real Hilbert space is separable by the countable sine basis.
-/

noncomputable section
open Set TopologicalSpace Kirchhoff Kirchhoff.Dirichlet
open scoped ContDiff RealInnerProductSpace

namespace Damping.Friction

private theorem dense_sines :
    Dense (Submodule.span ℝ (range sineBasis) : Set StringSpace) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr sineBasis.dense_span

theorem string_separable : SeparableSpace StringSpace := by
  rw [← isSeparable_univ_iff, ← dense_sines.closure_eq, isSeparable_closure]
  exact (countable_range sineBasis).isSeparable.span

theorem smooth_law :
    ContDiff ℝ ∞ (fun s : ℝ => 1 + s) ∧ ∀ s : ℝ, 0 ≤ s → 1 ≤ 1 + s :=
  ⟨contDiff_const.add contDiff_id,fun _ hs => le_add_of_nonneg_right hs⟩

def powerGraph (q : ℝ) : Submodule ℝ (StringSpace × StringSpace) where
  carrier := {p | Power q p.1 p.2}
  zero_mem' := by
    change Power q 0 0
    intro n
    simp
  add_mem' := by
    rintro ⟨u,v⟩ ⟨x,y⟩ (hu : Power q u v) (hx : Power q x y)
    exact hu.add hx
  smul_mem' := by
    rintro a ⟨u,v⟩ (hu : Power q u v)
    exact hu.smul a

def powerOperator (q : ℝ) : StringSpace →ₗ.[ℝ] StringSpace :=
  (powerGraph q).toLinearPMap

theorem powerOperator_graph (q : ℝ) (x y : StringSpace) :
    (x,y) ∈ (powerOperator q).graph ↔ Power q x y := by
  have h : (powerOperator q).graph = powerGraph q := by
    apply Submodule.toLinearPMap_graph_eq
    rintro ⟨u,v⟩ (hu : Power q u v) (hz : u = 0)
    change v = 0
    rw [hz] at hu
    exact hu.singleValued (show Power q 0 0 by intro n; simp)
  rw [h]
  rfl

theorem powerOperator_dense (q : ℝ) : Dense ((powerOperator q).domain : Set StringSpace) := by
  apply dense_sines.mono
  change Submodule.span ℝ (range sineBasis) ≤ (powerOperator q).domain
  apply Submodule.span_le.mpr
  rintro x ⟨n,rfl⟩
  exact LinearPMap.mem_domain_iff.mpr
    ⟨_,(powerOperator_graph q _ _).mpr (diagonal_basis sineBasis q n)⟩

theorem powerOperator_selfAdjoint (q : ℝ) : IsSelfAdjoint (powerOperator q) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (powerOperator_dense q)]
  ext ⟨u,v⟩
  rw [Submodule.mem_adjoint_iff]
  change (∀ x y : StringSpace, (x,y) ∈ (powerOperator q).graph →
    ⟪y,u⟫ - ⟪x,v⟫ = 0) ↔ _
  simp only [powerOperator_graph, sub_eq_zero]
  exact diagonal_selfAdjoint.symm

theorem powerOperator_positive {q : ℝ} (hq : 0 ≤ q) (x : (powerOperator q).domain) :
    ‖(x : StringSpace)‖^2 ≤ ⟪(x : StringSpace), powerOperator q x⟫ :=
  ((powerOperator_graph q _ _).mp ((powerOperator q).mem_graph x)).positive hq

theorem laplacian_graph :
    ((powerOperator 1).graph : Set (StringSpace × StringSpace)) = closure classicalGraph := by
  rw [closure_classicalGraph]
  ext ⟨x,y⟩
  exact powerOperator_graph 1 x y

theorem square_root_graph (x z : StringSpace) :
    (x,z) ∈ (powerOperator 1).graph ↔
      ∃ y, (x,y) ∈ (powerOperator (1/2)).graph ∧ (y,z) ∈ (powerOperator (1/2)).graph := by
  simp only [powerOperator_graph]
  simpa only [show (1:ℝ)/2 + 1/2 = 1 by norm_num] using
    (diagonal_add_iff (e := sineBasis) (x := x) (z := z) (r := 1/2) (s := 1/2) (by norm_num))

/-- Equivalent form in terms of partial linear operator graphs. -/
theorem isStrong_iff_operator (ε : ℝ) (J : Set ℝ) (x y : StringSpace)
    (U : ℝ → StringSpace) :
    IsStrong ε J x y U ↔
      0 ∈ J ∧ U 0 = x ∧ derivWithin U J 0 = y ∧ ContDiffOn ℝ 2 U J ∧
      ∃ D A : ℝ → StringSpace,
        ContDiffOn ℝ 1 (fun t => (U t,D t)) J ∧ ContinuousOn (fun t => (U t,A t)) J ∧
        (∀ t ∈ J, (U t,D t) ∈ (powerOperator (1/2)).graph ∧ (U t,A t) ∈ (powerOperator 1).graph) ∧
        ∀ t ∈ J, ε • derivWithin (derivWithin U J) J t + derivWithin U J t +
          (1 + ‖D t‖^2) • A t = 0 := by
  simp only [IsStrong, powerOperator_graph]

end Damping.Friction
