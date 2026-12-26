module

public import Damping.DiniConverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Continuous minorant for discontinuous spectral weights

The averaging interval always lies to the left of the current frequency.
All estimates are pointwise, including at jumps of the weight.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {γ φ : ℝ → ℝ} {θ r : ℝ}

noncomputable def leftAverage (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in x - 1..x, φ (max t 1)

private theorem extend_monotone (hφ : MonotoneOn φ (Ici 1)) :
    Monotone (fun t : ℝ => φ (max t 1)) := by
  intro x y hxy
  exact hφ (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
    (max_le_max hxy le_rfl)

/-- Continuity follows by writing the moving average as a difference of
two continuous primitives. -/
theorem continuous_leftAverage (hφ : MonotoneOn φ (Ici 1)) :
    Continuous (leftAverage φ) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun t : ℝ => φ (max t 1)) volume a b :=
    (extend_monotone hφ).intervalIntegrable
  have hc := intervalIntegral.continuous_primitive hi 0
  have heq : leftAverage φ = fun x =>
      (∫ t in (0 : ℝ)..x, φ (max t 1)) - ∫ t in (0 : ℝ)..(x - 1), φ (max t 1) := by
    funext x
    exact (intervalIntegral.integral_interval_sub_left (hi 0 x) (hi 0 (x - 1))).symm
  rw [heq]
  exact hc.sub (hc.comp (continuous_id.sub continuous_const))

theorem monotone_leftAverage (hφ : MonotoneOn φ (Ici 1)) :
    Monotone (leftAverage φ) := by
  have trans (x : ℝ) : leftAverage φ x =
      ∫ t in (-1 : ℝ)..0, φ (max (t + x) 1) := by
    rw [intervalIntegral.integral_comp_add_right (fun t => φ (max t 1)) x]
    simp only [leftAverage, zero_add, sub_eq_add_neg, add_comm (-1 : ℝ)]
  have hm (x : ℝ) : Monotone (fun t : ℝ => φ (max (t + x) 1)) :=
    fun _ _ ht => extend_monotone hφ (add_le_add_left ht x)
  intro x y hxy
  rw [trans x, trans y]
  exact intervalIntegral.integral_mono (by norm_num) (hm x).intervalIntegrable
    (hm y).intervalIntegrable (fun _ => extend_monotone hφ (by linarith))

theorem leftAverage_bounds (hφ : MonotoneOn φ (Ici 1)) (x : ℝ) :
    φ (max (x - 1) 1) ≤ leftAverage φ x ∧ leftAverage φ x ≤ φ (max x 1) := by
  have hm := extend_monotone hφ
  have hi : IntervalIntegrable (fun t : ℝ => φ (max t 1)) volume (x - 1) x :=
    hm.intervalIntegrable
  have hle : x - 1 ≤ x := by linarith
  constructor
  · have hc : IntervalIntegrable (fun _ : ℝ => φ (max (x - 1) 1)) volume (x - 1) x :=
      intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hle hc hi (fun _ hx => hm hx.1)
    simpa [leftAverage, intervalIntegral.integral_const] using h
  · have hc : IntervalIntegrable (fun _ : ℝ => φ (max x 1)) volume (x - 1) x :=
      intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hle hi hc (fun _ hx => hm hx.2)
    simpa [leftAverage, intervalIntegral.integral_const] using h

theorem leftAverage_catches_up (hφ : MonotoneOn φ (Ici 1)) {x : ℝ} (hx : 1 ≤ x) :
    φ x ≤ leftAverage φ (2 * x) := by
  have hxy : x ≤ 2 * x - 1 := by linarith
  exact (hφ hx (mem_Ici.mpr (le_max_right _ _)) (hxy.trans (le_max_left _ _))).trans
    (leftAverage_bounds hφ _).1

/-- A delayed pointwise comparison suffices for both divergence tests. -/
theorem shifted_test {W : ℝ → ℝ} {c : ℝ}
    (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hW : MonotoneOn W (Ici 1)) (hW0 : ∀ x ≥ 1, 0 ≤ W x)
    (hc : 0 < c) (hshift : ∀ x ≥ 1, c * (φ x + γ x) ≤ W (2 * x)) :
    (¬ IntegrableOn (fun x => (1 + γ x) * W x / x ^ 2) (Ioi 1)) ∧
      Osgood.Diverges W (fun x => x / (1 + γ x)) := by
  have hd := not_summable_dyadic_of_shift hγ hγ0 hθ hquot hφ hφ0 hI hW hW0 hc hshift
  exact ⟨fun hi => hd (summable_increments_of_integrableOn hγ hγ0 hW hW0 hi),
    Osgood.diverges_of_dyadic hW (cutoff_pos hγ0) hd⟩

/-- A continuous nondecreasing minorant for the radius-`r` data,
preserving both divergence criteria. -/
theorem exists_continuous_minorant (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hr : 0 < r) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧
      (¬ IntegrableOn (fun x => (1 + γ x) * (ψ x + γ x) / x ^ 2) (Ioi 1)) ∧
      Osgood.Diverges (fun x => ψ x + γ x) (fun x => x / (1 + γ x)) := by
  let ψ : ℝ → ℝ := fun x => r * leftAverage φ x
  have hm : Monotone ψ := fun _ _ hxy =>
    mul_le_mul_of_nonneg_left (monotone_leftAverage hφ hxy) hr.le
  have hp (x : ℝ) : 0 ≤ ψ x :=
    mul_nonneg hr.le ((hφ0 _ (le_max_right _ _)).trans (leftAverage_bounds hφ x).1)
  have hW : MonotoneOn (fun x => ψ x + γ x) (Ici 1) :=
    fun _ hx _ hy hxy => add_le_add (hm hxy) (hγ hx hy hxy)
  have hW0 (x : ℝ) (hx : 1 ≤ x) := add_nonneg (hp x) (hγ0 x hx)
  have hshift (x : ℝ) (hx : 1 ≤ x) :
      min r 1 * (φ x + γ x) ≤ ψ (2 * x) + γ (2 * x) := by
    have hxy : x ≤ 2 * x := by linarith
    rw [mul_add]
    exact add_le_add
      (mul_le_mul (min_le_left r 1) (leftAverage_catches_up hφ hx) (hφ0 x hx) hr.le)
      ((mul_le_of_le_one_left (hγ0 x hx) (min_le_right r 1)).trans (hγ hx (hx.trans hxy) hxy))
  have hdiv := shifted_test hγ hγ0 hθ hquot hφ hφ0 hI hW hW0
    (lt_min hr zero_lt_one) hshift
  refine ⟨ψ, continuous_const.mul (continuous_leftAverage hφ), hm, hp, ?_, hdiv⟩
  · intro x hx
    have hu := (leftAverage_bounds hφ x).2
    rw [max_eq_left hx] at hu
    exact mul_le_mul_of_nonneg_left hu hr.le

end Damping.Dini
