module

public import Weights.DomainPower
public import Weights.DomainLaplacian

/-!
# Successive graph pairs from spectral powers

The spectral definition of the domain uses the compactified resolvent
variable. The factor that must be cancelled can vanish at zero in the
spectrum. Its operator is injective by uniqueness of a finite spectral
value, so cancellation requires no spectral gap.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {q : ℝ} {x y z : E}

theorem HasSpectralPower.add_one_iff_graph (hy : HasSpectralPower hA hn q x y)
    (hq : 0 ≤ q) : HasSpectralPower hA hn (q+1) x z ↔ (y,z) ∈ A.graph := by
  let T := shiftedInverse_unit hA hn
  have hs : Function.Injective (T.calculus (shiftPower hq)) := by
    intro u v huv
    have hu : HasSpectralPower hA hn q 0 (u-v) := by
      rw [hasSpectralPower_iff hA hn hq, map_zero, map_sub, sub_eq_zero]
      exact huv
    have hz : HasSpectralPower hA hn q 0 0 := by
      rw [hasSpectralPower_iff hA hn hq, map_zero, map_zero]
    exact sub_eq_zero.mp (hu.unique hz)
  have hq' : 0 ≤ q+1 := add_nonneg hq zero_le_one
  have h₁ : shiftPower hq' = shiftPower hq * shiftPower zero_le_one := by
    ext t
    exact Real.rpow_add_of_nonneg t.property.1 hq zero_le_one
  have h₂ : complementPower hq' = complementPower zero_le_one * complementPower hq := by
    rw [mul_comm]
    ext t
    exact Real.rpow_add_of_nonneg (sub_nonneg.mpr t.property.2) hq zero_le_one
  rw [hasSpectralPower_iff hA hn hq] at hy
  rw [hasSpectralPower_iff hA hn hq', h₁, h₂, ← hasSpectralPower_one hA hn,
    hasSpectralPower_iff hA hn zero_le_one]
  rw [IsUnitOperator.calculus_prod, IsUnitOperator.calculus_prod, ← hy,
    ← IsUnitOperator.calculus_prod _ (complementPower zero_le_one),
    mul_comm (complementPower zero_le_one), IsUnitOperator.calculus_prod]
  exact hs.eq_iff

/-- All nonnegative integral spectral powers at a vector form a single
operator graph tower. -/
theorem spectralPower_tower_graph {u : ℕ → E}
    (h : ∀ k : ℕ, HasSpectralPower hA hn (k : ℝ) x (u k)) (k : ℕ) :
    (u k,u (k+1)) ∈ A.graph := by
  rw [← (h k).add_one_iff_graph (Nat.cast_nonneg k), ← Nat.cast_succ]
  exact h (k+1)

theorem graph_tower_spectralPower (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A)
    {u : ℕ → E} (h : ∀ k, (u k,u (k+1)) ∈ A.graph) (k : ℕ) :
    HasSpectralPower hA hn (k : ℝ) (u 0) (u k) := by
  induction k with
  | zero => rw [Nat.cast_zero, hasSpectralPower_zero]
  | succ k ih =>
    rw [Nat.cast_succ, ih.add_one_iff_graph (Nat.cast_nonneg k)]
    exact h k

end Kirchhoff.Weights
