module

public import Damping.SpectralModel
public import Damping.SpectralResolvent
public import Weights.DomainWeyl

@[expose] public section

/-!
# Real spectral points in an arbitrary multiplication representation

A unit approximate eigenvector at c² cannot have a transform supported
entirely outside a frequency window of positive radius around c. The
argument works at c = 0 as well as at strictly positive frequencies.
-/

noncomputable section

open Set MeasureTheory Filter Kirchhoff.Weights
open scoped InnerProductSpace

namespace Damping.Spectral

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Y] {ν : Measure Y} {A : H →ₗ.[ℝ] H}
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

/-- The graph and domain formulations of nonnegativity coincide. -/
theorem nonnegative_iff : Nonnegative A ↔ OperatorNonnegative A := by
  constructor
  · intro h x z hx
    rw [real_inner_comm]
    exact h.graph hx
  · intro h x
    have he := h _ _ (A.mem_graph x)
    rw [real_inner_comm] at he
    exact he

private theorem away_sq {c x r : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hr : 0 < r)
    (ha : x ∉ Icc (c-r) (c+r)) : r ^ 2 ≤ |x ^ 2 - c ^ 2| := by
  have h : r ≤ |x-c| := by
    apply le_of_not_gt
    intro he
    obtain ⟨h₁,h₂⟩ := abs_lt.mp he
    exact ha ⟨by linarith, by linarith⟩
  have h' : |x-c| ≤ x+c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hc), sq]
  exact mul_le_mul (h.trans h') h hr.le (add_nonneg hx hc)

variable [CompleteSpace H]

theorem Represents.window_nontrivial (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : c ∈ frequencySpectrum A) {r : ℝ} (hr : 0 < r) :
    ∃ x : H, ¬ ∀ᵐ y ∂ν, ω y ∈ Icc (c-r) (c+r) → U x y = 0 := by
  obtain ⟨x,z,hg,hx,he⟩ := operatorSpectrum_unit_quasimode hA hc.2 (sq_pos_of_pos hr)
  refine ⟨x, fun hz => ?_⟩
  have hl : ‖r^2 • U x‖ ≤ ‖U z - c^2 • U x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hz, (hU.2.2 x z).mp hg, Lp.coeFn_smul (r^2) (U x),
      Lp.coeFn_smul (c^2) (U x), Lp.coeFn_sub (U z) (c^2 • U x)] with y hy hz' hr' hc' hsub
    rw [hr', Pi.smul_apply, hsub, Pi.sub_apply, hc', Pi.smul_apply, hz', ← sub_smul]
    by_cases hy' : ω y ∈ Icc (c-r) (c+r)
    · simp [hy hy']
    · rw [norm_smul, norm_smul, Real.norm_eq_abs (r^2), Real.norm_eq_abs (ω y ^ 2 - c ^ 2),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (away_sq hc.1 (hU.2.1 y) hr hy') (norm_nonneg _)
  rw [← map_smul, ← map_smul, ← map_sub, U.norm_map, U.norm_map,
    norm_smul_of_nonneg (sq_nonneg _), hx, mul_one] at hl
  exact he.not_ge hl

theorem Represents.window_positive (hU : Represents A U ω) (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : c ∈ frequencySpectrum A) {r : ℝ} (hr : 0 < r) :
    0 < ν (ω ⁻¹' Icc (c-r) (c+r)) := by
  obtain ⟨x,hx⟩ := hU.window_nontrivial hA hc hr
  refine pos_of_ne_zero fun h => hx ?_
  have hz : ∀ᵐ y ∂ν, ω y ∉ Icc (c-r) (c+r) := by
    rw [ae_iff]
    simp only [not_not]
    exact h
  exact hz.mono (fun _ hy hmem => (hy hmem).elim)

end Damping.Spectral
