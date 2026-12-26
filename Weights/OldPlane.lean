module

public import Weights.OldControl
public import Weights.PhaseTransfer

@[expose] public section

/-!
# Conversion to the plane used in the phase and prepared-line estimates

The same constant works for the Euclidean norm. Chronological products
commute with the coordinate change, including the empty product.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Cascade.Directions Cascade.Products

variable {C : ℝ} {A : PairOp} {T : ℕ → PairOp} {s t n : ℕ}

theorem length_asPair (z : Plane) : length (asPair z) = ‖z‖ := by
  apply (sq_eq_sq₀ (length_nonneg _) (norm_nonneg _)).mp
  rw [length_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

theorem norm_asPair_symm (z : Pair) : ‖asPair.symm z‖ = length z := by
  rw [← length_asPair, ContinuousLinearEquiv.apply_symm_apply]

theorem Area.plane_det (h : Area A) : (ofPairOp A).det = 1 := by
  rw [ofPairOp_det, pair_det]
  have hd := h (1,0) (0,1)
  simp only [Hill.wedge, mul_one, mul_zero, sub_zero] at hd
  rw [mul_comm (A (0,1)).1]
  exact hd

theorem Controlled.plane_norm (h : Controlled C A) : ‖ofPairOp A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun z => ?_
  rw [ofPairOp_apply, norm_asPair_symm, ← length_asPair]
  exact h.euclideanForward _

theorem Controlled.plane_inverse (h : Controlled C A) (ha : Area A) :
    ∃ B : Op, B * ofPairOp A = 1 ∧ ofPairOp A * B = 1 ∧ ‖B‖ ≤ C :=
  ⟨adjugate _, adjugate_mul ha.plane_det, mul_adjugate ha.plane_det,
    (norm_adjugate _).trans_le h.plane_norm⟩

theorem plane_segment (T : ℕ → PairOp) (s n : ℕ) :
    segment (fun u => ofPairOp (T u)) s n = ofPairOp (segment T s n) := by
  induction n with
  | zero => rw [segment_zero, segment_zero, map_one]
  | succ n ih => rw [segment_succ, segment_succ, ih, map_mul]

theorem Controlled.plane_segment_norm (h : Controlled C (segment T s n)) :
    ‖segment (fun u => ofPairOp (T u)) s n‖ ≤ C := by
  rw [plane_segment]
  exact h.plane_norm

theorem product_bound (h : ∀ u v, s ≤ u → u ≤ v → v ≤ t →
    Controlled C (segment T u (v-u))) :
    Phase.ProductBound (fun u => ofPairOp (T u)) s t C := by
  intro u n hu hv
  have hc := h u (u+n) hu (Nat.le_add_right _ _) hv
  rw [Nat.add_sub_cancel_left] at hc
  exact hc.plane_segment_norm

end Kirchhoff.Weights.Old
