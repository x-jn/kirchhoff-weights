module

public import Weights.DomainForms
public import Weights.DomainGradient
public import Weights.DomainWaves

/-!
# Relatively dense frequencies on every nonempty Euclidean open set

Both self-adjoint operators are constructed from their real gradient forms.
There is no assumption on boundedness, connectedness or the boundary.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

/-- The Dirichlet or variational Neumann Laplacian, defined via the
inverse at minus one on restricted real Lebesgue space. -/
def laplacian (Ω : Set (Space d)) (b : Boundary) : H Ω →ₗ.[ℝ] H Ω :=
  ClosedForm.operator (F := EnergySpace Ω b) (E := H Ω) (embedding Ω b)

/-- The defining variational equation imposes the boundary condition
through the chosen energy space. -/
def IsLaplacianImage (b : Boundary) (x f : H Ω) : Prop :=
  ∃ u : EnergySpace Ω b, embedding Ω b u = x ∧
    ∀ v : EnergySpace Ω b, ⟪gradient Ω b u, gradient Ω b v⟫ = ⟪f, embedding Ω b v⟫

private theorem variational_graph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {j : F →L[ℝ] E} (hd : DenseRange j) {q : F → F → ℝ}
    (hi : ∀ u v, ⟪u, v⟫ = ⟪j u, j v⟫ + q u v) (x f : E) :
    (x, f) ∈ (ClosedForm.operator j).graph ↔
      ∃ u : F, j u = x ∧ ∀ v : F, q u v = ⟪f, j v⟫ := by
  rw [ClosedForm.variational hd]
  constructor
  · rintro ⟨u, rfl, hu⟩
    refine ⟨u, rfl, fun v => ?_⟩
    have h := hu v
    rw [hi, inner_add_left] at h
    linarith
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u, rfl, fun v => by rw [hi, inner_add_left, hu, add_comm]⟩

theorem laplacian_graph (ho : IsOpen Ω) (b : Boundary) (x f : H Ω) :
    (x, f) ∈ (laplacian Ω b).graph ↔ IsLaplacianImage b x f := by
  have hd := embedding_dense ho b
  have hi := energy_inner (Ω := Ω) (b := b)
  exact @variational_graph (H Ω) inferInstance inferInstance inferInstance
    (EnergySpace Ω b) inferInstance inferInstance inferInstance
    (embedding Ω b) hd (fun u v => ⟪gradient Ω b u, gradient Ω b v⟫) hi x f

theorem laplacian_selfAdjoint (ho : IsOpen Ω) (b : Boundary) :
    IsSelfAdjoint (laplacian Ω b) :=
  ClosedForm.selfAdjoint (F := EnergySpace Ω b) (E := H Ω) (embedding_dense ho b)

theorem laplacian_nonnegative (ho : IsOpen Ω) (b : Boundary) :
    OperatorNonnegative (laplacian Ω b) :=
  ClosedForm.nonnegative (F := EnergySpace Ω b) (E := H Ω) (embedding_dense ho b) embedding_le

theorem laplacian_test (ho : IsOpen Ω) (b : Boundary) (φ : Test Ω) :
    (φ.val, φ.laplacian.val) ∈ (laplacian Ω b).graph := by
  refine (laplacian_graph ho b _ _).mpr ⟨φ.inSpace b, rfl, fun v => ?_⟩
  rw [Test.gradient_inSpace, real_inner_comm, gradient_test, real_inner_comm]

/-- The operator graph is the ordinary negative Laplacian in distributions. -/
theorem distributional_laplacian (ho : IsOpen Ω) {b : Boundary} {x f : H Ω}
    (hf : (x, f) ∈ (laplacian Ω b).graph) (φ : Test Ω) :
    ⟪f, φ.val⟫ = ⟪x, φ.laplacian.val⟫ := by
  obtain ⟨u, rfl, hu⟩ := (laplacian_graph ho b x f).mp hf
  have h := hu (φ.inSpace b)
  rw [Test.gradient_inSpace, Test.embedding_inSpace, gradient_test] at h
  exact h.symm

/-- On the operator domain, the quadratic form is the squared weak gradient
norm. This identifies the strain appearing in the Kirchhoff coefficient. -/
theorem laplacian_strain (ho : IsOpen Ω) {b : Boundary} {x f : H Ω}
    (hf : (x, f) ∈ (laplacian Ω b).graph) :
    ∃ g : Grad Ω, IsWeakGradient x g ∧ ⟪f, x⟫ = ‖g‖ ^ 2 := by
  obtain ⟨u, rfl, hu⟩ := (laplacian_graph ho b x f).mp hf
  exact ⟨gradient Ω b u, gradient_weak u,
    (hu u).symm.trans (real_inner_self_eq_norm_sq _)⟩

/-- The spectral hypothesis of the operator theorem, without a pure point
restriction, for both Euclidean energy forms. -/
theorem laplacian_relativelyDense (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) : RelativelyDense (frequencySpectrum (laplacian Ω b)) :=
  relativelyDense_of_laplacian_on_tests hd ho hne _ (laplacian_selfAdjoint ho b)
    (laplacian_test ho b)

/-- The two self-adjoint realizations satisfy all three operator hypotheses. -/
theorem euclidean_operator_hypotheses (hd : 0 < d) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (b : Boundary) :
    IsSelfAdjoint (laplacian Ω b) ∧ OperatorNonnegative (laplacian Ω b) ∧
      RelativelyDense (frequencySpectrum (laplacian Ω b)) :=
  ⟨laplacian_selfAdjoint ho b, laplacian_nonnegative ho b, laplacian_relativelyDense hd ho hne b⟩

end Kirchhoff.Weights.Domains
