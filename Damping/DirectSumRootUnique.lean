module

public import Damping.DirectSumRootSpectrum
public import Weights.DomainPolynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-!
# Uniqueness of the nonnegative self-adjoint root

For R = (1+A)⁻¹, the bounded positive contraction T = B R satisfies
T² = R - R². Polynomial approximation makes T unique. The two
coordinates R and T then recover the *whole* graph of B.
-/
noncomputable section
open Kirchhoff.Weights Polynomial
open scoped InnerProductSpace Polynomial unitInterval
namespace Damping.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness for bounded positive contractions on a real Hilbert space.
Only the polynomial bound and scalar Weierstrass approximation are needed. -/
theorem equal_of_unit_square {T S : H →L[ℝ] H} (hT : IsUnitOperator T)
    (hS : IsUnitOperator S) (he : T ^ 2 = S ^ 2) : T = S := by
  by_contra hn
  have hd : 0 < ‖T - S‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let δ := ‖T - S‖ / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 Real.sqrt
    Real.continuous_sqrt.continuousOn δ hδ
  let q : ℝ[X] := X - p.comp (X ^ 2)
  have hq (t : ℝ) (ht : t ∈ I) : |q.eval t| ≤ δ := by
    have h := hp (t ^ 2) ⟨sq_nonneg _, by nlinarith [ht.1, ht.2]⟩
    rw [Real.sqrt_sq ht.1] at h
    simp only [q, eval_sub, eval_X, eval_comp, eval_pow, abs_sub_comm t]
    exact h.le
  have h₁ := hT.poly_bound q hδ.le hq
  have h₂ := hS.poly_bound q hδ.le hq
  simp only [q, map_sub, aeval_X, aeval_comp, map_pow, he] at h₁ h₂
  have h := norm_sub_le (T - aeval (S ^ 2) p) (S - aeval (S ^ 2) p)
  rw [sub_sub_sub_cancel_right] at h
  dsimp only [δ] at h₁ h₂
  linarith

namespace GraphSquare

variable [CompleteSpace H] {B C A : H →ₗ.[ℝ] H} {R T : H →L[ℝ] H}

private theorem inner_graph (hB : IsSelfAdjoint B) {x z u v : H}
    (hx : (x,z) ∈ B.graph) (hu : (u,v) ∈ B.graph) :
    ⟪z, u⟫_ℝ = ⟪x, v⟫_ℝ := by
  have ha := LinearPMap.adjoint_graph_eq_graph_adjoint hB.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hB] at ha
  rw [ha, Submodule.mem_adjoint_iff] at hu
  exact sub_eq_zero.mp (hu x z hx)

/-- Polarization of the quadratic form on the original operator domain
against the full square-root domain. -/
theorem form (hs : GraphSquare B A) (hB : IsSelfAdjoint B) {x z y u v : H}
    (hx : (x,z) ∈ A.graph) (hu : (x,u) ∈ B.graph) (hv : (y,v) ∈ B.graph) :
    ⟪z, y⟫_ℝ = ⟪u, v⟫_ℝ := by
  obtain ⟨t,ht,hz⟩ := (hs x z).mp hx
  rw [B.mem_graph_snd_inj hu ht rfl]
  exact inner_graph hB hz hv

theorem square_nonnegative (hs : GraphSquare B A) (hB : IsSelfAdjoint B) :
    OperatorNonnegative A := by
  intro x z hx
  obtain ⟨y,hy,hz⟩ := (hs x z).mp hx
  rw [inner_graph hB hz hy, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- This relation defines the action of the bounded transform via the
two pieces of the graph of the square. -/
private def Factors (B : H →ₗ.[ℝ] H) (R T : H →L[ℝ] H) : Prop :=
  ∀ u : H, (R u, T u) ∈ B.graph ∧ (T u, u - R u) ∈ B.graph

private theorem exists_factors (hs : GraphSquare B A) (hB : IsSelfAdjoint B)
    (hn : OperatorNonnegative B) (hr : IsRealResolvent A (-1) R) :
    ∃ T, Factors B R T ∧ IsUnitOperator T := by
  have h (x : H) : ∃ y : H, (R x,y) ∈ B.graph ∧ (y,x - R x) ∈ B.graph := by
    apply (hs _ _).mp
    simpa only [neg_one_smul, sub_eq_add_neg] using hr.right x
  choose f hf using h
  let L : H →ₗ[ℝ] H := {
    toFun := f
    map_add' := by
      intro x y
      exact B.mem_graph_snd_inj (hf _).1
        (show (R x + R y, f x + f y) ∈ B.graph from B.graph.add_mem (hf x).1 (hf y).1)
        (map_add R x y)
    map_smul' := by
      intro a x
      exact B.mem_graph_snd_inj (hf _).1
        (show (a • R x, a • f x) ∈ B.graph from B.graph.smul_mem a (hf x).1)
        (map_smul R a x) }
  have hbound (x : H) : ‖L x‖ ≤ 1 * ‖x‖ := by
    change ‖f x‖ ≤ 1 * ‖x‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, inner_graph hB (hf x).1 (hf x).2]
    have hsq := norm_add_sq_real (R x) (x - R x)
    rw [add_sub_cancel] at hsq
    linarith [sq_nonneg ‖R x‖, sq_nonneg ‖x - R x‖,
      show 0 ≤ ⟪R x, x - R x⟫_ℝ by
        rw [← inner_graph hB (hf x).1 (hf x).2, real_inner_self_eq_norm_sq]
        exact sq_nonneg _]
  let T := L.mkContinuous 1 hbound
  have ht : Factors B R T := hf
  refine ⟨T,ht,?_⟩
  constructor
  · intro x y
    have h₁ := inner_graph hB (ht x).1 (ht y).1
    have h₂ := inner_graph hB (ht x).2 (ht y).2
    rw [inner_sub_left, inner_sub_right] at h₂
    linarith
  · intro x
    have h₁ := hn _ _ (ht x).1
    have h₂ := hn _ _ (ht x).2
    rw [real_inner_comm, inner_sub_right] at h₂
    linarith
  · intro x
    have hh := norm_inner_le_norm (𝕜 := ℝ) (T x) x
    rw [Real.norm_eq_abs] at hh
    have hx : ‖T x‖ ≤ ‖x‖ := (hbound x).trans (one_mul _).le
    rw [sq]
    exact ((le_abs_self _).trans hh).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

omit [CompleteSpace H] in
private theorem graph_iff (hs : GraphSquare B A) (hr : IsRealResolvent A (-1) R)
    (ht : Factors B R T) (x z : H) :
    (x,z) ∈ B.graph ↔ R z = T x ∧ T z = x - R x := by
  constructor
  · intro hx
    have h : (x - R x,z - T x) ∈ B.graph := B.graph.sub_mem hx (ht x).1
    have hh := (hs _ _).mpr ⟨x - R x, (ht x).2, h⟩
    have he := hr.left hh
    rw [neg_one_smul, sub_neg_eq_add, sub_add_cancel] at he
    exact ⟨he, B.mem_graph_snd_inj (ht z).1 (ht x).2 he⟩
  · rintro ⟨he,hf⟩
    have h := B.graph.add_mem (ht x).1 (ht z).2
    change (R x + T z, T x + (z - R z)) ∈ B.graph at h
    rwa [he, hf, add_sub_cancel, add_sub_cancel] at h

omit [CompleteSpace H] in
private theorem sq_eq (hs : GraphSquare B A) (hr : IsRealResolvent A (-1) R)
    (ht : Factors B R T) : T ^ 2 = R - R ^ 2 := by
  ext x
  rw [pow_two, pow_two]
  exact ((hs.graph_iff hr ht _ _).mp (ht x).1).2

/-- Every nonnegative self-adjoint square root is unique, without a
separability or boundedness assumption on A. -/
theorem unique (hs : GraphSquare B A) (hs' : GraphSquare C A) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hn : OperatorNonnegative B)
    (hC : IsSelfAdjoint C) (hn' : OperatorNonnegative C) : B = C := by
  obtain ⟨R,hr⟩ := exists_shiftedInverse hA (hs.square_nonnegative hB)
  obtain ⟨T,ht,hT⟩ := hs.exists_factors hB hn hr
  obtain ⟨S,hu,hS⟩ := hs'.exists_factors hC hn' hr
  have he := equal_of_unit_square hT hS ((hs.sq_eq hr ht).trans (hs'.sq_eq hr hu).symm)
  subst S
  apply LinearPMap.eq_of_eq_graph
  ext p
  rcases p with ⟨x,z⟩
  rw [hs.graph_iff hr ht, hs'.graph_iff hr hu]

end GraphSquare
end Damping.Spectral
