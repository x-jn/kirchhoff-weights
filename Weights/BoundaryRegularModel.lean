module

public import Damping.SpectralEquation

@[expose] public section

/-!
# Smooth graph towers and the physical strong equation in a real model

The input and the damping image are the original Hilbert-space curves.
No spatial eigenbasis or freedom to choose a different damping vector is
needed.
-/

noncomputable section

namespace Damping.Spectral

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {A : H →ₗ.[ℝ] H} {ξ g : Y → ℝ}
  {P Q D : ℝ → H} {J : Set ℝ} {T : ℝ}

theorem SmoothPowers.graph_tower (h : SmoothPowers U ξ J P) (hU : Represents A U ξ) :
    ∃ X : ℕ → ℝ → H, X 0 = P ∧
      (∀ k, ∀ t ∈ J, (X k t,X (k+1) t) ∈ A.graph) ∧
      ∀ k, ContDiffOn ℝ ∞ (X k) J := by
  have hx (k : ℕ) : ∃ X : ℝ → H, ContDiffOn ℝ ∞ X J ∧
      (∀ t ∈ J, Multiplies U (fun y => ξ y ^ (2 * (k : ℝ))) (P t) (X t)) ∧
      (k = 0 → X = P) := by
    cases k with
    | zero =>
      refine ⟨P,h.1,fun t _ => Eventually.of_forall fun y => ?_,fun _ => rfl⟩
      simp
    | succ k =>
      obtain ⟨X,hs,hX⟩ := h.2 (k.succ : ℝ) (Nat.cast_nonneg _)
      exact ⟨X,hs,hX,fun h0 => (Nat.succ_ne_zero k h0).elim⟩
  choose X hs hm he using hx
  refine ⟨X,he 0 rfl,?_,hs⟩
  intro k t ht
  refine hU.power_step (Nat.cast_nonneg k) (hm k t ht) ?_
  simpa only [Nat.cast_succ] using hm (k+1) t ht

/-- In a real multiplication representation the squared norm of the
root equals the quadratic form of the graph value. -/
theorem Represents.root_norm_sq (hU : Represents A U ξ) {x y z : H}
    (hm : Multiplies U ξ x y) (hz : (x,z) ∈ A.graph) : ‖y‖ ^ 2 = ⟪z,x⟫ := by
  rw [← real_inner_self_eq_norm_sq,← U.inner_map_map y y,← U.inner_map_map z x,
    L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hm,(hU.2.2 x z).mp hz] with t ht ht'
  rw [ht,ht',Real.inner_apply,Real.inner_apply,smul_eq_mul,smul_eq_mul]
  ring

/-- The actual acceleration and the given damping curve satisfy the
strong equation with the coefficient expressed through the first graph
pair. -/
theorem SmoothEvolution.physical_graph (h : SmoothEvolution A U ξ g T P Q)
    (hD : ∀ t ∈ Ico 0 T, Multiplies U g (Q t) (D t)) :
    ∃ (X : ℕ → ℝ → H) (Z : ℝ → H), X 0 = P ∧
      (∀ k, ∀ t ∈ Ico 0 T, (X k t,X (k+1) t) ∈ A.graph) ∧
      (∀ k, ContDiffOn ℝ ∞ (X k) (Ico 0 T)) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt (X 0) (Q t) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt Q (Z t) (Ico 0 T) t) ∧
      ∀ t ∈ Ico 0 T, Z t + (2 : ℝ) • D t + (1 + ⟪X 1 t,X 0 t⟫) • X 1 t = 0 := by
  obtain ⟨X,h0,hg,hs⟩ := h.powers.1.graph_tower h.representation
  obtain ⟨L,_,hL,hE,_⟩ := h.equations
  obtain ⟨R,D',Z,_,_,_,he⟩ := hE.acceleration
  refine ⟨X,Z,h0,hg,hs,h0.symm ▸ hE.derivative,fun t ht => (he t ht).2.2.1,?_⟩
  intro t ht
  obtain ⟨hr,hd,_,heq⟩ := he t ht
  have hx : (P t,X 1 t) ∈ A.graph := by rw [← h0]; exact hg 0 t ht
  have hR : R t = X 1 t := Multiplies.unique (U := U) (w := fun y => ξ y ^ 2)
    ((h.representation.2.2 _ _).mp hr) ((h.representation.2.2 _ _).mp hx)
  rw [hd.unique (hD t ht),hR,h.representation.root_norm_sq (hL t ht) hx] at heq
  rw [h0]
  exact heq

end Damping.Spectral
