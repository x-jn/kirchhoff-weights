module

public import Weights.DomainTests

/-!
# The two closed gradient forms on any Euclidean open set

Dirichlet uses the closure in L² × (L²)^d of compactly supported smooth
test pairs. Neumann uses the distributional gradient with no trace restriction.
All value and gradient statements refer to real restricted Lebesgue measure.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Function
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

/-- The unshifted boundary choices, meaningful without a boundary trace. -/
inductive Boundary where
  | dirichlet
  | neumann
  deriving DecidableEq

/-- Value and gradient are the components in the ambient product Hilbert space. -/
def valueMap (Ω : Set (Space d)) : Pair Ω →L[ℝ] H Ω := WithLp.fstL 2 ℝ _ _

def gradientMap (Ω : Set (Space d)) : Pair Ω →L[ℝ] Grad Ω := WithLp.sndL 2 ℝ _ _

/-- The distributional gradient identity tested in every coordinate. -/
def IsWeakGradient (u : H Ω) (g : Grad Ω) : Prop :=
  ∀ (φ : Test Ω) (i : Fin d), ⟪g i, φ.val⟫ = -⟪u, (φ.der i).val⟫

theorem IsWeakGradient.unique (ho : IsOpen Ω) {u : H Ω} {g g' : Grad Ω}
    (h : IsWeakGradient u g) (h' : IsWeakGradient u g') : g = g' := by
  apply PiLp.ext
  intro i
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_test ho
  intro φ
  rw [inner_sub_left, h φ i, h' φ i, sub_self]

/-- The full weak-gradient graph, before imposing any boundary constraint. -/
def weakGraph (Ω : Set (Space d)) : Submodule ℝ (Pair Ω) where
  carrier := {p | IsWeakGradient (valueMap Ω p) (gradientMap Ω p)}
  zero_mem' := by
    intro φ i
    simp
  add_mem' := by
    intro p q hp hq φ i
    simp only [map_add, PiLp.add_apply, inner_add_left, hp φ i, hq φ i, neg_add]
  smul_mem' := by
    intro a p hp φ i
    simp only [map_smul, PiLp.smul_apply, real_inner_smul_left, hp φ i, mul_neg]

theorem weakGraph_closed (Ω : Set (Space d)) :
    IsClosed (weakGraph Ω : Set (Pair Ω)) := by
  change IsClosed {p : Pair Ω | ∀ φ : Test Ω, ∀ i : Fin d,
    ⟪gradientMap Ω p i, φ.val⟫ = -⟪valueMap Ω p, (φ.der i).val⟫}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun φ => isClosed_iInter fun i => ?_
  apply isClosed_eq
  · exact ((PiLp.continuous_apply _ _ i).comp (gradientMap Ω).continuous).inner
      continuous_const
  · exact ((valueMap Ω).continuous.inner continuous_const).neg

theorem testGraph_le_weakGraph (Ω : Set (Space d)) : testGraph Ω ≤ weakGraph Ω := by
  rintro p ⟨φ, rfl⟩ ψ i
  exact φ.by_parts ψ i

/-- The dense cores in the two graph norms. The Neumann core is already closed. -/
def formCore (Ω : Set (Space d)) : Boundary → Submodule ℝ (Pair Ω)
  | .dirichlet => testGraph Ω
  | .neumann => weakGraph Ω

/-- The two graph subspaces with the full value plus gradient norm. -/
def gradientSpace (Ω : Set (Space d)) (b : Boundary) : Submodule ℝ (Pair Ω) :=
  (formCore Ω b).topologicalClosure

theorem gradientSpace_dirichlet (Ω : Set (Space d)) :
    gradientSpace Ω .dirichlet = (testGraph Ω).topologicalClosure := rfl

theorem gradientSpace_neumann (Ω : Set (Space d)) :
    gradientSpace Ω .neumann = weakGraph Ω := by
  apply le_antisymm
  · exact (weakGraph Ω).topologicalClosure_minimal le_rfl (weakGraph_closed Ω)
  · exact (weakGraph Ω).le_topologicalClosure

theorem gradientSpace_le_weakGraph (Ω : Set (Space d)) (b : Boundary) :
    gradientSpace Ω b ≤ weakGraph Ω := by
  cases b
  · exact (testGraph Ω).topologicalClosure_minimal (testGraph_le_weakGraph Ω)
      (weakGraph_closed Ω)
  · exact (gradientSpace_neumann Ω).le

theorem testGraph_le_gradientSpace (Ω : Set (Space d)) (b : Boundary) :
    testGraph Ω ≤ gradientSpace Ω b := by
  cases b
  · exact (testGraph Ω).le_topologicalClosure
  · rw [gradientSpace_neumann]
    exact testGraph_le_weakGraph Ω

/-- The form domain as a Hilbert space. -/
abbrev EnergySpace (Ω : Set (Space d)) (b : Boundary) := ↥(gradientSpace Ω b)

instance energyCompleteSpace (Ω : Set (Space d)) (b : Boundary) :
    CompleteSpace (EnergySpace Ω b) :=
  (formCore Ω b).isClosed_topologicalClosure.completeSpace_coe

/-- Natural embedding of the form space into scalar L². -/
def embedding (Ω : Set (Space d)) (b : Boundary) : EnergySpace Ω b →L[ℝ] H Ω :=
  (valueMap Ω).comp (gradientSpace Ω b).subtypeL

/-- The weak gradient on the chosen form domain. -/
def gradient (Ω : Set (Space d)) (b : Boundary) : EnergySpace Ω b →L[ℝ] Grad Ω :=
  (gradientMap Ω).comp (gradientSpace Ω b).subtypeL

variable {b : Boundary}

theorem gradient_weak (u : EnergySpace Ω b) :
    IsWeakGradient (embedding Ω b u) (gradient Ω b u) :=
  gradientSpace_le_weakGraph Ω b u.property

theorem embedding_injective (ho : IsOpen Ω) (b : Boundary) :
    Injective (embedding Ω b) := by
  intro u v h
  have hv := gradient_weak v
  rw [← h] at hv
  have hg := (gradient_weak u).unique ho hv
  exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext h hg))

theorem energy_inner (u v : EnergySpace Ω b) :
    ⟪u, v⟫ = ⟪embedding Ω b u, embedding Ω b v⟫ + ⟪gradient Ω b u, gradient Ω b v⟫ := rfl

theorem embedding_le (u : EnergySpace Ω b) : ‖embedding Ω b u‖ ≤ ‖u‖ := by
  have h := energy_inner u u
  simp only [real_inner_self_eq_norm_sq] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [sq_nonneg ‖gradient Ω b u‖]

def Test.inSpace (φ : Test Ω) (b : Boundary) : EnergySpace Ω b :=
  ⟨φ.pair, testGraph_le_gradientSpace Ω b ⟨φ, rfl⟩⟩

@[simp] theorem Test.embedding_inSpace (φ : Test Ω) (b : Boundary) :
    embedding Ω b (φ.inSpace b) = φ.val := rfl

@[simp] theorem Test.gradient_inSpace (φ : Test Ω) (b : Boundary) :
    gradient Ω b (φ.inSpace b) = φ.grad := rfl

theorem embedding_dense (ho : IsOpen Ω) (b : Boundary) : DenseRange (embedding Ω b) := by
  intro u
  exact closure_mono (show range (Test.val (Ω := Ω)) ⊆ range (embedding Ω b) by
    rintro _ ⟨φ, rfl⟩
    exact ⟨φ.inSpace b, rfl⟩) (Test.denseRange_val ho u)

/-- The same Green identity works for both form domains. -/
theorem gradient_test (u : EnergySpace Ω b) (φ : Test Ω) :
    ⟪gradient Ω b u, φ.grad⟫ = ⟪embedding Ω b u, φ.laplacian.val⟫ := by
  rw [PiLp.inner_apply, φ.laplacian_val, inner_neg_right, inner_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => gradient_weak u (φ.der i) i

end Kirchhoff.Weights.Domains
