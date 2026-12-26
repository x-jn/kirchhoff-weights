module

public import Damping.OsgoodControl
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrable comparison after the spectral split

The constants in front of total dissipation and of the initial tail
are kept separate. The same inequality handles the finite horizon
and the exponentially damped tail on an unbounded interval.
-/

noncomputable section
open Set MeasureTheory
namespace Damping.Split

variable {A B F D I H n₀ n η r a b k : ℝ}

/-- Absorb the high-frequency term using the positive value of the
running cutoff at frequency one. -/
theorem absorb_tail (hA : 0 ≤ A) (hn₀ : 0 < n₀) (hn : n₀ ≤ n)
    (hr : 0 ≤ r) (hI : I ≤ B)
    (h : H ≤ n * ((1 + n₀⁻¹) * r * I + (1 + η⁻¹) * D) + 3 * r * F) :
    A * H ≤ n * (A * ((1 + η⁻¹) * D +
      ((1 + n₀⁻¹) * B + 3 * n₀⁻¹ * |F|) * r)) := by
  have hn' : 0 ≤ n := hn₀.le.trans hn
  have hz : 1 ≤ n * n₀⁻¹ := by rwa [← div_eq_mul_inv, one_le_div hn₀]
  have htail : 3 * r * F ≤ 3 * r * |F| * (n * n₀⁻¹) :=
    (mul_le_mul_of_nonneg_left (le_abs_self F) (by positivity : 0 ≤ 3 * r)).trans
      (le_mul_of_one_le_right (by positivity) hz)
  apply (mul_le_mul_of_nonneg_left h hA).trans
  have hcore := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hI
      (by positivity : 0 ≤ (1 + n₀⁻¹) * r)) (le_refl ((1 + η⁻¹) * D))) hn'
  exact (mul_le_mul_of_nonneg_left (add_le_add hcore htail) hA).trans_eq (by ring)

variable {J : Set ℝ} {d : ℝ → ℝ}

/-- The demodulated tail has finite integral if the interval is bounded
or the rate has a strictly positive lower bound. -/
theorem tail_control (hk : 0 < k)
    (hh : (η = 0 ∧ ∃ T : ℝ, ∀ t ∈ J, t ≤ T) ∨ 0 < η) :
    ∃ M : ℝ, ∀ t ∈ J, a ≤ t →
      IntervalIntegrable (fun s => Real.exp (-(k*η) * (s-a))) volume a t ∧
      (∫ s in a..t, Real.exp (-(k*η) * (s-a))) ≤ M := by
  rcases hh with ⟨rfl, T, hT⟩ | hη
  · refine ⟨T - a, fun t ht _ => ?_⟩
    simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact sub_le_sub (hT _ ht) le_rfl
  · exact ⟨1 / (k*η), fun _ _ ht => Osgood.exp_control (mul_pos hk hη) ht⟩

/-- Uniform integral bound on the scalar majorant used at every cutoff.
No global integrability of the first spectral moment is assumed. -/
theorem time_control (hA : 0 ≤ A) (hB : 0 ≤ B) (hn₀ : 0 < n₀)
    (hk : 0 < k) (hη : 0 ≤ η) (F : ℝ)
    (hh : (η = 0 ∧ ∃ T : ℝ, ∀ t ∈ J, t ≤ T) ∨ 0 < η)
    (hd : ∀ t ∈ J, a ≤ t → IntervalIntegrable d volume a t ∧ (∫ s in a..t, d s) ≤ B) :
    let g (s : ℝ) := A * ((1 + η⁻¹) * d s +
      ((1 + n₀⁻¹) * B + 3 * n₀⁻¹ * |F|) * Real.exp (-(k*η) * (s-a)))
    ∃ M : ℝ, ∀ t ∈ J, a ≤ t →
      IntervalIntegrable g volume a t ∧ (∫ s in a..t, g s) ≤ M := by
  intro g
  obtain ⟨R, hR⟩ := tail_control (a := a) hk hh
  let P := 1 + η⁻¹
  let Q := (1 + n₀⁻¹) * B + 3 * n₀⁻¹ * |F|
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨A * (P * B + Q * R), fun t ht hat => ?_⟩
  obtain ⟨hi, hle⟩ := hd t ht hat
  obtain ⟨hj, hle'⟩ := hR t ht hat
  refine ⟨((hi.const_mul P).add (hj.const_mul Q)).const_mul A, ?_⟩
  unfold g
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hi.const_mul P) (hj.const_mul Q), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hle hP) (mul_le_mul_of_nonneg_left hle' hQ)) hA

end Damping.Split
