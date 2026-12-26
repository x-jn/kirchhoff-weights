module

public import Damping.GrowthConsequences

@[expose] public section

/-!
# Damping estimates in rescaled clocks

Write ρ = ω / λ_j and ς = √β γ(ω) / λ_j. The damping ratio ς / ρ
does not change at a change of clock. These estimates use the pointwise H2
bound and therefore do not require continuity of γ.
-/

noncomputable section

namespace Damping.Waits

open Filter
open scoped Topology

variable {R a C β ω : ℝ} {γ : ℝ → ℝ} {U : ℕ → ℝ} {l j : ℕ}

/-- A geometric step bound propagates over a whole band. -/
theorem geom_step_iterate {r : ℝ} (hr : 0 ≤ r) (hU : ∀ n, U (n + 1) ≤ r * U n)
    (j n : ℕ) : U (j + n) ≤ r ^ n * U j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (hU (j + n)).trans (mul_le_mul_of_nonneg_left ih hr)

/-- Scaling by √β does not increase the damping in the finite-chain
regime. Only the damping at the selected frequency is needed here. -/
theorem scaled_damping_le (hβ : β ≤ 1) (hγ0 : 0 ≤ γ ω) (hγ : 1 + γ ω ≤ U l) :
    Real.sqrt β * γ ω ≤ U l := by
  have hs : Real.sqrt β ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hβ
  exact (mul_le_of_le_one_left hγ0 hs).trans ((le_add_of_nonneg_left zero_le_one).trans hγ)

/-- Cancellation at the change of clock. Both physical frequency and
generation scale are strictly positive. -/
theorem damping_ratio_eq (hR : 0 < R) (ha : 1 < a) (hω : 0 < ω) (j : ℕ) :
    (Real.sqrt β * γ ω / freq R a j) / (ω / freq R a j) = Real.sqrt β * γ ω / ω := by
  have hfj := freq_pos hR (zero_lt_one.trans ha) j
  field_simp

/-- The damping ratio is bounded by the error scale of the label
generation, regardless of the generation of the edge. -/
theorem damping_ratio_le (hR : 0 < R) (ha : 1 < a) (hβ : β ≤ 1) (hω : 0 < ω)
    (hωlow : freq R a l ≤ C * ω) (hγ0 : 0 ≤ γ ω) (hγ : 1 + γ ω ≤ U l) (j : ℕ) :
    (Real.sqrt β * γ ω / freq R a j) / (ω / freq R a j) ≤ C * err U R a l := by
  have hf := freq_pos hR (zero_lt_one.trans ha) l
  have hu : 0 ≤ U l := (add_nonneg zero_le_one hγ0).trans hγ
  rw [damping_ratio_eq hR ha hω, div_le_iff₀ hω, err, ← mul_div_assoc,
    div_mul_eq_mul_div, le_div_iff₀ hf]
  calc
    Real.sqrt β * γ ω * freq R a l ≤ U l * freq R a l :=
      mul_le_mul_of_nonneg_right (scaled_damping_le hβ hγ0 hγ) hf.le
    _ ≤ U l * (C * ω) := mul_le_mul_of_nonneg_left hωlow hu
    _ = C * U l * ω := by rw [← mul_assoc, mul_comm (U l)]

/-- The bounds of `eq:dm`, with an explicit band constant `a ^ (K+1)`. -/
theorem damping_bounds (hR : 0 < R) (ha : 1 < a) (hβ : β ≤ 1) (hω : 0 < ω)
    (hωlow : freq R a l ≤ C * ω) (hγ0 : 0 ≤ γ ω) (hγ : 1 + γ ω ≤ U l)
    (hU : ∀ n, U n ≤ U (n + 1) ∧ U (n + 1) ≤ a * U n) (j K : ℕ) :
    0 ≤ Real.sqrt β * γ ω / freq R a j ∧
    Real.sqrt β * γ ω / freq R a j ≤ U l / freq R a j ∧
    (l ≤ j → Real.sqrt β * γ ω / freq R a j ≤ err U R a j) ∧
    (l ≤ j + K + 1 → Real.sqrt β * γ ω / freq R a j ≤ a ^ (K + 1) * err U R a j) ∧
    (Real.sqrt β * γ ω / freq R a j) / (ω / freq R a j) ≤ C * err U R a l := by
  have ha0 := zero_lt_one.trans ha
  have hfj := (freq_pos hR ha0 j).le
  have hm : Monotone U := monotone_nat_of_le_succ fun i => (hU i).1
  have hle := scaled_damping_le hβ hγ0 hγ
  refine ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hγ0) hfj,
    div_le_div_of_nonneg_right hle hfj,
    fun h => div_le_div_of_nonneg_right (hle.trans (hm h)) hfj, ?_,
    damping_ratio_le hR ha hβ hω hωlow hγ0 hγ j⟩
  intro h
  rw [Nat.add_assoc] at h
  rw [err, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hle.trans (hm h)).trans
    (geom_step_iterate ha0.le (fun n => (hU n).2) j (K + 1))) hfj

/-- Uniform little-o in the label, its frequency, and the edge clock.
No uniform bound on the number of labels is needed. -/
theorem damping_ratio_small {𝒰 ℋ : ℝ → ℕ → ℝ}
    (ha : 1 < a) (hβ : β ≤ 1) (hC : 0 < C)
    (hseq : ∀ᶠ R : ℝ in atTop, ∀ n, 1 ≤ 𝒰 R n ∧ 1 ≤ ℋ R n)
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun n => ℋ R n * 𝒰 R n / freq R a n))
    (hsmall : Tendsto (fun R => ∑' n, ℋ R n * 𝒰 R n / freq R a n) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (l j : ℕ) (ω : ℝ), 0 < ω → freq R a l ≤ C * ω →
      0 ≤ γ ω → 1 + γ ω ≤ 𝒰 R l →
      (Real.sqrt β * γ ω / freq R a j) / (ω / freq R a j) < δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    uniform_cost_small ha hseq hs hsmall (div_pos hδ hC)] with R hR hbound
  intro l j ω hω hωlow hγ0 hγ
  have h := (hbound l).2.1.trans_lt (hbound l).2.2
  exact (damping_ratio_le hR ha hβ hω hωlow hγ0 hγ j).trans_lt
    ((lt_div_iff₀' hC).mp h)

end Damping.Waits
