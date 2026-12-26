module

public import Unified.StageSchedule

@[expose] public section

/-!
# Polynomial and exponential factors at a common threshold

Only the logarithm-squared lower bound of H2 enters here. Both estimates
hold for all generations simultaneously, including the coming labels.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Filter Real Finset
open scoped Topology

def moment (a R α : ℝ) (S : ℕ → ℝ) (n : ℕ) (c : ℝ) (l : ℕ) : ℝ :=
  freq R a l ^ n * cutoff α S l ^ c

variable {a R α c C η : ℝ} {U S H : ℕ → ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem cutoff_pos (α : ℝ) (S : ℕ → ℝ) (l : ℕ) : 0 < cutoff α S l := exp_pos _

theorem Schedule.moment_nonneg (h : Schedule a R U S H) (α : ℝ) (n : ℕ) (c : ℝ) (l : ℕ) :
    0 ≤ moment a R α S n c l :=
  mul_nonneg (pow_nonneg (freq_pos h.rpos h.apos l).le _)
    (Real.rpow_nonneg (cutoff_pos α S l).le _)

namespace Family

theorem moment_le (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (n : ℕ) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ l,
      moment a R α (𝒮 R) n c l ≤ (freq R a l)⁻¹ := by
  have hu := exp_le_freq_pow h.growth h.log_sq
    (show 0 < α*c/4 by positivity) (↑(n+1 : ℕ))
  filter_upwards [hu, h.schedules] with R he t
  intro l
  have hp := freq_pos t.rpos t.apos l
  have he' := he l
  rw [rpow_neg hp.le, Real.rpow_natCast, pow_succ] at he'
  have hh : cutoff α (𝒮 R) l ^ c = exp (-(α*c/4) * 𝒮 R l) := by
    rw [cutoff, Real.rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  rw [moment, hh]
  exact (mul_le_mul_of_nonneg_left he' (pow_nonneg hp.le n)).trans_eq (by field_simp)

theorem moments (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (n : ℕ) (hc : 0 < c) :
    (∀ᶠ R : ℝ in atTop, Summable (moment a R α (𝒮 R) n c)) ∧
    Tendsto (fun R => ∑' l, moment a R α (𝒮 R) n c l) atTop (𝓝 0) := by
  have hm := h.moment_le hα n hc
  have hs : ∀ᶠ R : ℝ in atTop, Summable (moment a R α (𝒮 R) n c) := by
    filter_upwards [hm,h.schedules] with R hle t
    exact Summable.of_nonneg_of_le (t.moment_nonneg α n c) hle
      (inv_freq_hasSum h.growth R).summable
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he := hi.mul_const (1-a⁻¹)⁻¹
  rw [zero_mul] at he
  refine ⟨hs, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_⟩
  · exact h.schedules.mono fun _ t => tsum_nonneg (t.moment_nonneg α n c)
  · filter_upwards [hm,hs] with R hle hsum
    have hh := inv_freq_hasSum h.growth R
    exact (hsum.tsum_le_tsum hle hh.summable).trans_eq hh.tsum_eq

theorem small_moment (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (n : ℕ) (hc : 0 < c)
    (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ F : Finset ℕ,
      C * ∑ l ∈ F, moment a R α (𝒮 R) n c l ≤ η := by
  obtain ⟨hs,ht⟩ := h.moments hα n hc
  have he := ht.const_mul C
  rw [mul_zero] at he
  filter_upwards [hs, h.schedules, he.eventually_le_const hη] with R hsum t hle
  intro F
  exact (mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum F (fun _ _ => t.moment_nonneg α n c _)) hC).trans hle

theorem absorb (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (n : ℕ) (hc : 0 < c)
    (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ l,
      C * (freq R a l ^ n * cutoff α (𝒮 R) l ^ c) ≤ η := by
  filter_upwards [h.small_moment hα n hc hC hη] with R hR
  intro l
  simpa only [sum_singleton, moment] using hR {l}

end Family
end Kirchhoff.Unified.Stage

