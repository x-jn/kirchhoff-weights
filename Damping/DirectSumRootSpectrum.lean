module

public import Weights.DomainResolvent

@[expose] public section

/-!
# Spectrum of an unbounded nonnegative square root

The square identity is a statement about graphs, in particular about the
domains. The proof of spectral mapping only uses real resolvents. It applies
to any nonnegative self-adjoint square root, independently of coordinates.
-/
noncomputable section

open Kirchhoff.Weights
namespace Damping.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equality of the graph of A with the composite graph of B followed by B. -/
def GraphSquare (B A : H →ₗ.[ℝ] H) : Prop :=
  ∀ x z : H, (x,z) ∈ A.graph ↔ ∃ y : H, (x,y) ∈ B.graph ∧ (y,z) ∈ B.graph

namespace GraphSquare

variable [CompleteSpace H] {B A : H →ₗ.[ℝ] H} {c : ℝ}

/-- The two factors of the quadratic polynomial give the inverse estimate
on the square domain. -/
private theorem of_two_resolvents (hs : GraphSquare B A) (hA : IsSelfAdjoint A)
    {P Q : H →L[ℝ] H} (hP : IsRealResolvent B c P) (hQ : IsRealResolvent B (-c) Q) :
    ∃ R, IsRealResolvent A (c ^ 2) R := by
  apply exists_resolvent_of_lower_bound hA (mul_nonneg (norm_nonneg P) (norm_nonneg Q))
  intro x z hx
  obtain ⟨y, hy, hz⟩ := (hs x z).mp hx
  have h := B.graph.sub_mem hz (B.graph.smul_mem c hy)
  change (y - c • x, z - c • y) ∈ B.graph at h
  have he : z - c • y - (-c) • (y - c • x) = z - c ^ 2 • x := by module
  rw [mul_assoc, ← he]
  exact (hP.norm_le hy).trans (mul_le_mul_of_nonneg_left (hQ.norm_le h) (norm_nonneg _))

/-- To go the other way we first move a graph vector into the square
domain with the contraction (1+B)⁻¹. -/
private theorem of_square_resolvent (hs : GraphSquare B A) (hB : IsSelfAdjoint B)
    (hn : OperatorNonnegative B) {Q : H →L[ℝ] H} (hQ : IsRealResolvent A (c ^ 2) Q) :
    ∃ P, IsRealResolvent B c P := by
  let R := shiftedInverse hB hn
  have hr : IsRealResolvent B (-1) R := shiftedInverse_spec hB hn
  let K := 1 + |1+c| * (‖Q‖ * (1 + |c-1|))
  apply exists_resolvent_of_lower_bound hB (show 0 ≤ K by dsimp [K]; positivity)
  intro x z hx
  let t := x - R x
  let d := z - c • x
  have ht : (R x, t) ∈ B.graph := by
    simpa only [t, neg_one_smul, sub_eq_add_neg] using hr.right x
  have hu : (t, z - t) ∈ B.graph := B.graph.sub_mem hx ht
  have hv : (R x, z - t) ∈ A.graph := (hs _ _).mpr ⟨t, ht, hu⟩
  have hid : R d = t - c • R x := by
    have hz := hr.left hx
    rw [neg_one_smul, sub_neg_eq_add, map_add] at hz
    simp only [d, t, map_sub, map_smul, eq_sub_of_add_eq hz]
  have he : z - t - c ^ 2 • R x = d + (c-1) • R d := by
    rw [hid]
    dsimp only [t, d]
    module
  have hx' : x = R d + (1+c) • R x := by
    rw [hid]
    dsimp only [t]
    module
  have hd : ‖R d‖ ≤ ‖d‖ := shiftedInverse_bound hB hn _
  have he' : ‖z - t - c ^ 2 • R x‖ ≤ (1 + |c-1|) * ‖d‖ := by
    rw [he, add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hv' := (hQ.norm_le hv).trans (mul_le_mul_of_nonneg_left he' (norm_nonneg _))
  calc
    ‖x‖ = ‖R d + (1+c) • R x‖ := congrArg norm hx'
    _ ≤ ‖R d‖ + ‖(1+c) • R x‖ := norm_add_le _ _
    _ ≤ ‖d‖ + |1+c| * (‖Q‖ * ((1 + |c-1|) * ‖d‖)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hd (mul_le_mul_of_nonneg_left hv' (abs_nonneg _))
    _ = K * ‖z - c • x‖ := by simp only [K, d, add_mul, one_mul, mul_assoc]

/-- The nonnegative square-root convention for the frequencies equals
the ordinary real operator spectrum of every such square root. -/
theorem spectrum (hs : GraphSquare B A) (hB : IsSelfAdjoint B)
    (hn : OperatorNonnegative B) (hA : IsSelfAdjoint A) :
    operatorSpectrum B = frequencySpectrum A := by
  ext c
  constructor
  · intro hc
    refine ⟨operatorSpectrum_nonnegative hB hn hc, ?_⟩
    rintro ⟨Q, hQ⟩
    exact hc (hs.of_square_resolvent hB hn hQ)
  · rintro ⟨hc, hc'⟩ ⟨P, hP⟩
    have hm : ∃ Q, IsRealResolvent B (-c) Q := by
      rcases hc.eq_or_lt with he | hp
      · rw [← he, neg_zero]
        exact ⟨P, by rwa [he]⟩
      · by_contra h
        exact (not_le_of_gt (neg_lt_zero.mpr hp)) (operatorSpectrum_nonnegative hB hn
          (s := -c) h)
    obtain ⟨Q, hQ⟩ := hm
    exact hc' (hs.of_two_resolvents hA hP hQ)

end GraphSquare
end Damping.Spectral
