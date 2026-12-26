module

public import Weights.WaitData
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# Whole-cluster version of the data estimate

A measure in generation j may aggregate several labels. No atoms are
required. The mass hypothesis is on the actual spectral measure of the
data, and the frequency envelope must cover its full support almost surely.
-/

noncomputable section
namespace Kirchhoff.Weights

open Filter Real MeasureTheory Set
open scoped Topology ENNReal

variable {φ : ℝ → ℝ} {a R μ C Θ q : ℝ} {k : ℕ}

theorem summable_inv_sq_scale (ha : 1 < a) (R : ℝ) (k : ℕ) :
    Summable (fun j => 1 / scale R a (j+k) ^ 2) := by
  have ha0 := zero_lt_one.trans ha
  have hg : Summable (fun j : ℕ => (a⁻¹)^j) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)
  have hi : Function.Injective (fun j : ℕ => j*2) := by
    intro i j h
    change i * 2 = j * 2 at h
    omega
  refine ((hg.comp_injective hi).mul_left ((R * a ^ k) ^ 2)⁻¹).congr ?_
  intro j
  simp only [Function.comp_apply, scale, one_div, pow_add, pow_mul, mul_pow, mul_inv,
    inv_pow]
  ring

/-- A uniform initial mass bound lifts to the full weighted spectral
integral for every pair of positive real parameters. The measure of a
finite number of exceptional clusters is unrestricted apart from finiteness. -/
theorem weighted_cluster_integral (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (hR : 1 ≤ R) {ν : ℕ → Measure ℝ}
    (hfin : ∀ j, ν j univ ≠ ∞)
    (hsupp : ∀ j, ∀ᵐ x ∂ν j, x ∈ Icc 1 (scale R a (j+k)))
    (hC : 0 ≤ C) (hμ : 0 < μ)
    (htail : ∀ᶠ j in atTop, (ν j).real univ ≤ C * exp (-μ * wait φ a k R j))
    (hΘ : 0 < Θ) (hq : 0 < q) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (exp (Θ * φ x) * x ^ q) ∂Measure.sum ν) < ∞ := by
  let ω (j : ℕ) := scale R a (j+k)
  have hs : Summable (fun j => exp (Θ * φ (ω j)) * ω j ^ q * (ν j).real univ) := by
    refine summable_of_wait_tail (R := R) (a := a) (k := k) hw hf
      ((tendsto_scale hR ha).comp (tendsto_add_atTop_nat k))
      (summable_inv_sq_scale ha R k) (fun _ => measureReal_nonneg) hC hμ ?_ hΘ hq
    exact htail.mono fun j hj => Or.inr ⟨j, le_rfl, hj⟩
  refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
  rw [lintegral_sum_measure]
  refine lt_of_le_of_lt (tsum_le_tsum ?_) hs.tsum_ofReal_lt_top
  intro j
  have hj : 1 ≤ ω j := one_le_scale hR ha _
  have hx : 0 ≤ exp (Θ * φ (ω j)) * ω j ^ q :=
    mul_nonneg (exp_pos _).le (rpow_nonneg (zero_le_one.trans hj) _)
  dsimp only
  rw [ENNReal.ofReal_mul hx, ofReal_measureReal (hfin j), ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hsupp j] with x h
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw.2 h.1 hj h.2) hΘ.le))
    (rpow_le_rpow (zero_le_one.trans h.1) h.2 hq.le)
    (rpow_nonneg (zero_le_one.trans h.1) q) (exp_pos _).le)

end Kirchhoff.Weights
