module

public import Damping.DirectSumRootGraph
public import Damping.DirectSumRootSpectrum

@[expose] public section

/-!
# Identifying the square-root frequency spectrum

The graph identity in a real multiplication representation gives a
nonnegative self-adjoint square root. Its operator spectrum is exactly
the set of frequencies used in the geometric relative-density criterion.
-/
noncomputable section
open MeasureTheory Kirchhoff.Weights
namespace Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {A : H →ₗ.[ℝ] H}

/-- Membership in the square domain suffices for membership in the
first-power domain, even though the frequency may be unbounded. -/
theorem Represents.graphSquare (h : Represents A U ω) : GraphSquare (root U ω) A := by
  intro x z
  simp only [h.2.2, root_graph_iff]
  constructor
  · intro hz
    have hm : MemLp (fun y => ω y * U x y) 2 ν := by
      apply ((Lp.memLp (U x)).norm.add (Lp.memLp (U z)).norm).mono'
        (h.1.aestronglyMeasurable.mul (Lp.memLp (U x)).aestronglyMeasurable)
      filter_upwards [hz] with y hy
      rw [Pi.add_apply, Pi.mul_apply, hy, norm_smul, norm_mul, Real.norm_eq_abs (ω y ^ 2),
        abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs (ω y), abs_of_nonneg (h.2.1 y)]
      have hbound : ω y ≤ 1 + ω y ^ 2 := by nlinarith [sq_nonneg (ω y - 1)]
      simpa only [add_mul, one_mul] using
        mul_le_mul_of_nonneg_right hbound (norm_nonneg (U x y))
    let v := U.symm (hm.toLp _)
    have hv : Multiplies U ω x v := by
      unfold Multiplies v
      rw [U.apply_symm_apply]
      exact hm.coeFn_toLp
    refine ⟨v, hv, ?_⟩
    filter_upwards [hz, hv] with y hy hy'
    rw [hy, hy', sq, mul_smul]
  · rintro ⟨v, hv, hz⟩
    filter_upwards [hz, hv] with y hy hy'
    rw [hy, hy', sq, mul_smul]

theorem Represents.eq_square_multiplier (h : Represents A U ω) :
    A = root U (fun y => ω y ^ 2) := by
  apply LinearPMap.eq_of_eq_graph
  ext p
  rcases p with ⟨x,z⟩
  rw [h.2.2, root_graph_iff]
  rfl

theorem Represents.operator_nonnegative (h : Represents A U ω) : OperatorNonnegative A := by
  rw [h.eq_square_multiplier]
  exact root_nonnegative U _ (fun _ => sq_nonneg _)

variable [CompleteSpace H]

theorem Represents.operator_selfAdjoint (h : Represents A U ω) : IsSelfAdjoint A := by
  rw [h.eq_square_multiplier]
  exact root_selfAdjoint U _ (h.1.pow_const 2) (fun _ => sq_nonneg _)

/-- The representation alone suffices. Self-adjointness is recovered
from the maximal graph identity, for both the square and the root. -/
theorem Represents.sqrt_spectrum (h : Represents A U ω) :
    IsSelfAdjoint (root U ω) ∧ OperatorNonnegative (root U ω) ∧
      GraphSquare (root U ω) A ∧ operatorSpectrum (root U ω) = frequencySpectrum A := by
  have hB := root_selfAdjoint U ω h.1 h.2.1
  have hn := root_nonnegative U ω h.2.1
  exact ⟨hB, hn, h.graphSquare, h.graphSquare.spectrum hB hn h.operator_selfAdjoint⟩

end Damping.Spectral
