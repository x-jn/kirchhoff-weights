module

public import Damping.WaitsCriterion
public import Damping.PowersApply
public import Damping.LogWeightsThreshold

@[expose] public section

/-!
# Regressions on the extended integral

All integrals are on the closed ray starting at one. These tests address
the scalar threshold. At the upper damping endpoint the solution theorem
must use a separate minorant.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.Powers

variable {δ σ s p : ℝ} {φ : ℝ → ℝ}

theorem integral_finite_iff (hδ : 0 < δ) (hσ : 0 ≤ σ) (hφ : Weight φ) :
    Waits.criterion (power δ σ) φ < ⊤ ↔
      σ < 1/4 ∧ IntegrableOn (fun x => φ x * x^(2*σ-2)) (Ioi 1) := by
  rw [← Waits.finite_iff (power_mono hδ.le hσ)
    (fun _ hx => power_nonneg hδ.le σ hx) hφ.1 hφ.2]
  exact threshold_iff hδ hσ hφ

theorem integral_smooth (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    Waits.criterion (power δ σ) (fun _ => 0) = ⊤ ↔ 1/4 ≤ σ := by
  rw [← Waits.infinite_iff (power_mono hδ.le hσ)
    (fun _ hx => power_nonneg hδ.le σ hx) monotoneOn_const (fun _ _ => le_rfl)]
  exact smooth_diverges_iff hδ hσ

theorem integral_gevrey (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (hs : 0 < s) :
    Waits.criterion (power δ σ) (fun x => x^(1/s)) = ⊤ ↔ s ≤ critical σ := by
  have hφ : Weight (fun x : ℝ => x^(1/s)) :=
    ⟨fun _ hx _ _ hxy => rpow_le_rpow (zero_le_one.trans hx) hxy (by positivity),
      fun _ hx => rpow_nonneg (zero_le_one.trans hx) _⟩
  rw [← Waits.infinite_iff (power_mono hδ.le hσ)
    (fun _ hx => power_nonneg hδ.le σ hx) hφ.1 hφ.2,
    power_gevrey_iff hδ hσ hlt hs, not_lt]

theorem integral_log_damping (p : ℝ) :
    Waits.criterion (LogWeights.damping p) (fun _ => 0) = ⊤ ↔ p ≤ 1/2 := by
  rw [← Waits.infinite_iff ((LogWeights.damping_monotone p).monotoneOn _)
    (fun x _ => (LogWeights.damping_pos p x).le) monotoneOn_const (fun _ _ => le_rfl)]
  exact LogWeights.damping_diverges_iff p

theorem shifted_weight (hlt : σ ≤ 1/4) (p : ℝ) :
    Weight (LogWeights.criticalWeight σ p (max 4 (2*p))) := by
  have hb : 0 < max 4 (2*p) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp : p ≤ (1 - 2*σ) * max 4 (2*p) := by
    nlinarith only [le_max_right (4 : ℝ) (2*p),
      mul_le_mul_of_nonneg_right (show 1/2 ≤ 1 - 2*σ by linarith) hb.le]
  refine ⟨LogWeights.criticalWeight_mono hlt hb hp, fun x hx => ?_⟩
  exact div_nonneg (rpow_nonneg (zero_le_one.trans hx) _)
    (rpow_nonneg (add_nonneg hb.le (log_nonneg hx)) _)

/-- The low-frequency shift works for every real p. -/
theorem integral_log_weight (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) (p : ℝ) :
    Waits.criterion (power δ σ) (LogWeights.criticalWeight σ p (max 4 (2*p))) = ⊤ ↔
      p ≤ 1 := by
  have hφ := shifted_weight hlt.le p
  rw [← Waits.infinite_iff (power_mono hδ.le hσ)
    (fun _ hx => power_nonneg hδ.le σ hx) hφ.1 hφ.2,
    LogWeights.shifted_critical_dini_iff hδ hσ hlt p, not_lt]

theorem integral_common_finite (hδ : 0 < δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4) :
    Waits.criterion (power δ σ) (LogWeights.weight σ) < ⊤ :=
  (Waits.finite_iff (power_mono hδ.le hσ) (fun _ hx => power_nonneg hδ.le σ hx)
    (LogWeights.weight_mono hlt.le) (fun _ hx => LogWeights.weight_nonneg hx)).mp
    (LogWeights.weight_dini hδ hσ hlt)

end Damping.Powers
