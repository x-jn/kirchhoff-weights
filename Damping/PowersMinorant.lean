module

public import Damping.PowersCriteria
public import Damping.Osgood

@[expose] public section

/-!
# A common minorant on the closed range from one quarter to one half

The Osgood estimate uses only the square-root minorant. In particular, it
does not apply the sublinear damping hypothesis at the upper endpoint.
-/

noncomputable section

namespace Damping.Powers

open Real Set MeasureTheory

variable {δ σ x : ℝ}

/-- The minorant is imposed only at high frequencies. -/
theorem minorant_le (hδ : 0 ≤ δ) (hσ : 1/4 ≤ σ) (hx : 1 ≤ x) :
    δ * √x ≤ power δ σ x := by
  rw [power, Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hδ

theorem minorant_floor (hδ : 0 ≤ δ) (hx : 1 ≤ x) :
    δ ≤ δ * √x :=
  le_mul_of_one_le_right hδ ((Real.one_le_sqrt).mpr hx)

theorem minorant_cutoff_mono (hδ : 0 ≤ δ) :
    MonotoneOn (fun x => x / (1 + δ * √x)) (Ici 1) := by
  simpa only [Real.rpow_one, power_quarter] using
    (power_quotient_mono (σ := 1/4) (θ := 1) hδ (by norm_num) (by norm_num))

/-- The running maximum in the general criterion equals its right endpoint. -/
theorem minorant_cutoff_max (hδ : 0 ≤ δ) (hx : 1 ≤ x) :
    IsGreatest ((fun u : ℝ => u / (1 + δ * √u)) '' Icc 1 x) (x / (1 + δ * √x)) := by
  refine ⟨⟨x, ⟨hx, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact minorant_cutoff_mono hδ hu.1 hx hu.2

/-- Each doubling interval contributes at least a fixed positive constant
to the lower Stieltjes sum. -/
theorem minorant_block (hδ : 0 < δ) (hx : 1 ≤ x) :
    δ ^ 2 / 4 ≤ (δ * √(2*x) - δ * √x) / ((2*x) / (1 + δ * √(2*x))) := by
  have hx0 := zero_lt_one.trans_le hx
  have hu := Real.sq_sqrt (show 0 ≤ 2*x by positivity)
  have hv := Real.sq_sqrt hx0.le
  have hgap : 4 * √x ≤ 3 * √(2*x) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hu, hv, hx0]
  rw [div_div_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*x)]
  calc
    _ = δ * √(2*x) / 4 * (δ * √(2*x)) := by
      conv_lhs => rw [← hu]
      ring
    _ ≤ (δ * √(2*x) - δ * √x) * (1 + δ * √(2*x)) := by
      exact mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left hgap hδ.le])
        (le_add_of_nonneg_left zero_le_one) (by positivity)
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hδ.le))

private theorem diverges_of_block_bound {W n : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ≥ 1, c ≤ (W (2*x) - W x) / n (2*x)) :
    Osgood.Diverges W n := by
  apply Osgood.diverges_of_dyadic_partial
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (B / c)
  have hcN : B < ∑ _j ∈ Finset.range N, c := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (div_lt_iff₀ hc).mp hN
  refine ⟨N, hcN.trans_le (Finset.sum_le_sum ?_)⟩
  intro j _
  rw [pow_succ' (2 : ℝ) j]
  exact h ((2 : ℝ)^j) (one_le_pow₀ one_le_two)

theorem minorant_dyadic (hδ : 0 < δ) :
    Osgood.Diverges (fun x => δ * √x) (fun x => x / (1 + δ * √x)) :=
  diverges_of_block_bound (c := δ^2/4) (by positivity) (fun _ hx => minorant_block hδ hx)

/-- All damping and cutoff hypotheses for the zero-weight specialization
of Theorem 2.1 on the full closed range `1/4 ≤ σ ≤ 1/2`. -/
theorem power_global_input (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2) :
    Measurable (power δ σ) ∧
    (∀ x ≥ 0, 0 ≤ power δ σ x ∧ power δ σ x ≤ δ * (1+x)) ∧
    ContinuousOn (fun x => δ * √x) (Ici 1) ∧
    MonotoneOn (fun x => δ * √x) (Ici 1) ∧
    (∀ x ≥ 1, δ ≤ δ * √x ∧ δ * √x ≤ power δ σ x) ∧
    (∀ x ≥ 1, IsGreatest ((fun u : ℝ => u / (1 + δ * √u)) '' Icc 1 x)
      (x / (1 + δ * √x))) ∧
    Osgood.Diverges (fun x => δ * √x) (fun x => x / (1 + δ * √x)) := by
  have hs : 0 ≤ σ := by linarith
  exact ⟨power_measurable _ hs,
    fun _ hx => ⟨power_nonneg hδ.le _ hx, power_growth hδ.le hs hlt hx⟩,
    (continuous_const.mul Real.continuous_sqrt).continuousOn,
    fun _ _ _ _ hxy => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hδ.le,
    fun _ hx => ⟨minorant_floor hδ.le hx, minorant_le hδ.le hσ hx⟩,
    fun _ hx => minorant_cutoff_max hδ.le hx, minorant_dyadic hδ⟩

end Damping.Powers
