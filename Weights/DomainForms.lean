module

public import Weights.DomainSpectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Operators associated to real gradient forms

The ambient embedding j of a Hilbert form space furnishes the shifted
inverse j j*. No compact embedding or basis is involved. The argument
applies on arbitrary open sets, including the Neumann realization with
a kernel.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : E →ₗ.[ℝ] E} {s : ℝ} {R : E →L[ℝ] E}

namespace IsRealResolvent

/-- The inverse determines the graph, including its domain. -/
theorem graph_iff (hR : IsRealResolvent A s R) (x z : E) :
    (x, z) ∈ A.graph ↔ R (z - s • x) = x := by
  refine ⟨fun h => hR.left h, fun h => ?_⟩
  have h₁ := hR.right (z - s • x)
  rwa [h, sub_add_cancel] at h₁

theorem eq_zero_of_apply_eq_zero (hR : IsRealResolvent A s R) {x : E}
    (hx : R x = 0) : x = 0 := by
  have h := hR.right x
  rw [hx, smul_zero, add_zero] at h
  obtain ⟨w, hw, h'⟩ := A.mem_graph_iff.mp h
  have hw0 : w = 0 := Subtype.ext hw
  change A w = x at h'
  simpa [hw0] using h'.symm

theorem shift_symmetry (hR : IsRealResolvent A s R)
    (hsym : ∀ a b : E, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ)
    {x z u f : E} (hx : (x, z) ∈ A.graph) (hu : (u, f) ∈ A.graph) :
    ⟪z, u⟫_ℝ = ⟪x, f⟫_ℝ := by
  have h := hsym (z - s • x) (f - s • u)
  rw [hR.left hx, hR.left hu, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at h
  linarith

variable [CompleteSpace E]

/-- A symmetric real resolvent determines a self-adjoint operator. -/
theorem selfAdjoint (hR : IsRealResolvent A s R)
    (hsym : ∀ a b : E, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ) :
    IsSelfAdjoint A := by
  have hd : Dense (A.domain : Set E) := by
    have hz : A.domainᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      apply hR.eq_zero_of_apply_eq_zero
      apply ext_inner_right ℝ
      intro y
      rw [hsym, inner_zero_left]
      exact (A.domain.mem_orthogonal' x).mp hx _ (LinearPMap.mem_domain_iff.mpr
        ⟨_, hR.right y⟩)
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      ← Submodule.orthogonal_orthogonal_eq_closure, hz, Submodule.bot_orthogonal_eq_top]
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd]
  ext ⟨u, f⟩
  rw [Submodule.mem_adjoint_iff]
  change (∀ x z : E, (x, z) ∈ A.graph → ⟪z, u⟫_ℝ - ⟪x, f⟫_ℝ = 0) ↔ _
  refine ⟨fun h => ?_, fun h x z hx => sub_eq_zero.mpr (hR.shift_symmetry hsym hx h)⟩
  apply (hR.graph_iff u f).mpr
  apply ext_inner_left ℝ
  intro y
  have hh := h _ _ (hR.right y)
  rw [inner_add_left, real_inner_smul_left] at hh
  rw [← hsym, inner_sub_right, real_inner_smul_right]
  linarith

end IsRealResolvent

namespace ClosedForm

variable [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (j : F →L[ℝ] E)

/-- The bounded solution operator for the shifted variational problem. -/
def inverse : E →L[ℝ] E := j.comp (adjoint j)

/-- Graph of the form operator, defined by its shifted inverse. -/
def graph : Submodule ℝ (E × E) where
  carrier := {p | inverse j (p.2 + p.1) = p.1}
  zero_mem' := by change inverse j (0 + 0) = 0; simp
  add_mem' := by
    rintro ⟨x, z⟩ ⟨y, w⟩ (hx : inverse j (z + x) = x) (hy : inverse j (w + y) = y)
    change inverse j (z + w + (x + y)) = x + y
    rw [add_add_add_comm, map_add, hx, hy]
  smul_mem' := by
    rintro a ⟨x, z⟩ (h : inverse j (z + x) = x)
    change inverse j (a • z + a • x) = a • x
    rw [← smul_add, map_smul, h]

/-- The operator associated to the form whose full norm is the norm on F. -/
def operator : E →ₗ.[ℝ] E := (graph j).toLinearPMap

theorem inverse_symmetry (x y : E) : ⟪inverse j x, y⟫_ℝ = ⟪x, inverse j y⟫_ℝ := by
  change ⟪j (adjoint j x), y⟫_ℝ = ⟪x, j (adjoint j y)⟫_ℝ
  rw [← adjoint_inner_right, adjoint_inner_left]

variable {j}

theorem mem_graph_iff (hd : DenseRange j) (x z : E) :
    (x, z) ∈ (operator j).graph ↔ inverse j (z + x) = x := by
  have hg : (operator j).graph = graph j := by
    apply Submodule.toLinearPMap_graph_eq
    rintro ⟨u, f⟩ (h : inverse j (f + u) = u) (hu : u = 0)
    rw [hu, add_zero] at h
    change j (adjoint j f) = 0 at h
    have hf : adjoint j f = 0 :=
      (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [adjoint_inner_left, h, inner_zero_right])
    change f = 0
    apply ext_inner_right ℝ
    intro y
    rw [inner_zero_left]
    refine hd.induction_on (p := fun w => ⟪f, w⟫_ℝ = 0) y
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
    intro w
    rw [← adjoint_inner_left, hf, inner_zero_left]
  rw [hg]
  rfl

theorem resolvent (hd : DenseRange j) : IsRealResolvent (operator j) (-1) (inverse j) where
  right y := by
    rw [mem_graph_iff hd, neg_one_smul, ← sub_eq_add_neg, sub_add_cancel]
  left := by
    intro x z h
    rw [neg_one_smul, sub_neg_eq_add]
    exact (mem_graph_iff hd x z).mp h

theorem selfAdjoint (hd : DenseRange j) : IsSelfAdjoint (operator j) :=
  (resolvent hd).selfAdjoint (inverse_symmetry j)

/-- The unshifted variational equation for the full form norm. -/
theorem variational (hd : DenseRange j) (x z : E) :
    (x, z) ∈ (operator j).graph ↔
      ∃ u : F, j u = x ∧ ∀ v : F, ⟪u, v⟫_ℝ = ⟪z + x, j v⟫_ℝ := by
  rw [mem_graph_iff hd]
  constructor
  · intro h
    exact ⟨adjoint j (z + x), h, fun v => adjoint_inner_left j v _⟩
  · rintro ⟨u, hu, h⟩
    have he : adjoint j (z + x) = u := by
      apply ext_inner_right ℝ
      intro v
      rw [adjoint_inner_left, h]
    change j (adjoint j (z + x)) = x
    rwa [he]

theorem nonnegative (hd : DenseRange j) (hc : ∀ u, ‖j u‖ ≤ ‖u‖) :
    OperatorNonnegative (operator j) := by
  intro x z hx
  obtain ⟨u, rfl, h⟩ := (variational hd _ _).mp hx
  have he := h u
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  linarith [pow_le_pow_left₀ (norm_nonneg _) (hc u) 2]

end ClosedForm

end Kirchhoff.Weights
