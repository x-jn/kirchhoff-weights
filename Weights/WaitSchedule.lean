module

public import Weights.WaitChoice
public import Weights.StageWeightClock
public import Weights.Statement

@[expose] public section

/-!
# Passing the selected waits to the chronological clock

The same shift works on all clusters and the same small time budget
bounds every prefix of the cascade, independently of the additional returns.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory
open scoped Topology

variable {φ : ℝ → ℝ} {a R : ℝ}

theorem wait_schedule (hw : IsWeight φ) (hf : FiniteWeight φ) (ha : 1 < a) (k : ℕ) :
    ∀ᶠ R in atTop, StageWeight.Waits a R (wait φ a k R) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), wait_W1 hw.1 hw.2 hf ha k] with R hR h
  exact ⟨ha, hR, fun j => (h j).1, wait_mono hw.1 hw.2 hf ha k hR,
    (wait_cost hw.1 hw.2 hf ha k hR).1⟩

theorem wait_total (hw : IsWeight φ) (hf : FiniteWeight φ) (ha : 1 < a) (k : ℕ) :
    Tendsto (fun R => StageWeight.total a R (wait φ a k R)) atTop (𝓝 0) := by
  have h := (wait_W2 hw.1 hw.2 hf ha k).const_mul a
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact (wait_schedule hw hf ha k).mono fun _ hR => hR.total_nonneg
  · exact (wait_schedule hw hf ha k).mono fun _ hR => hR.total_le

/-- Shift selection and both time budgets. C is any fixed envelope for the
whole of each frequency cluster in generation j+1. -/
theorem schedule_for_clusters (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Tendsto (fun R => StageWeight.budget a R (wait φ a k R)) atTop (𝓝 0) ∧
      Tendsto (fun R => StageWeight.total a R (wait φ a k R)) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop,
        StageWeight.Waits a R (wait φ a k R) ∧
        Tendsto (fun j => Real.sqrt (tail (augmented φ) (scale R a (j+1)))) atTop (𝓝 0) ∧
        ∀ (j : ℕ) (ω : ℝ), 1 ≤ ω → ω ≤ C * scale R a (j+1) →
          ω ≤ scale R a (j+k) ∧
          φ ω ≤ Real.sqrt (tail (augmented φ) (scale R a (j+1))) * wait φ a k R j := by
  obtain ⟨k, hk, hc⟩ := exists_wait_shift ha C
  refine ⟨k, hk, wait_W2 hw.1 hw.2 hf ha k, wait_total hw hf ha k, ?_⟩
  filter_upwards [wait_schedule hw hf ha k] with R hR
  refine ⟨hR, wait_factor_tendsto_zero hf ha hR.scale, ?_⟩
  intro j ω hω h
  have hu := h.trans (hc R hR.scale j)
  exact ⟨hu, weight_le_wait hw.1 hw.2 hf ha hk hR.scale hω hu⟩

/-- A single lower threshold for R works for all truncation lengths and
admissible extras. The smallness parameter may be prescribed in advance. -/
theorem wait_node_budget (hw : IsWeight φ) (hf : FiniteWeight φ)
    (ha : 1 < a) (k W : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, StageWeight.Waits a R (wait φ a k R) ∧
      StageWeight.total a R (wait φ a k R) < δ ∧
      ∀ extra : ℕ → ℕ, (∀ m, extra m ≤ W) →
        let L := StageWeight.steps a R (wait φ a k R) extra
        StageWeight.Clock a R (wait φ a k R) L ∧
          Summable (fun s => StageWeight.varrho a R (StageWeight.gen L s)) ∧
          (∑' s, StageWeight.varrho a R (StageWeight.gen L s)) < δ := by
  have hs := (wait_total hw hf ha k).eventually (gt_mem_nhds
    (show 0 < δ / 24 by positivity))
  filter_upwards [wait_schedule hw hf ha k, hs, eventually_ge_atTop ((W : ℝ) ^ 2)]
    with R hR h hW
  have ht : StageWeight.total a R (wait φ a k R) < δ / 24 := h
  refine ⟨hR, by linarith, ?_⟩
  intro extra hx
  have hclock := hR.clock (Real.le_sqrt_of_sq_le hW) hx
  exact ⟨hclock, hclock.varrho_summable,
    (hclock.varrho_summable.tsum_le_of_sum_range_le hclock.sum_varrho).trans_lt
      (by linarith)⟩

end Kirchhoff.Weights
