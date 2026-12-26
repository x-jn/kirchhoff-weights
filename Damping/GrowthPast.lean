module

public import Damping.GrowthAccumulation
public import Damping.GrowthOld
public import Damping.GrowthEpsilon

@[expose] public section

/-!
# Backward damping and the initial exponential bound

In the far past we allow two inverse products, as needed in the
difference estimate. The positive exponent of backward damping is paid
before discarding the excess decay of the prepared line. In particular
the local calculation retains a margin beyond `exp (-μ H)`.
-/

noncomputable section

namespace Damping.Waits

open Filter Finset
open scoped Topology

variable {μ α a θ C₀ : ℝ}

/-- The actual backward growth bound is `ε_l^(-1/16)`. -/
theorem inv_cutoff_bound {S : ℕ → ℝ} {l : ℕ} {b : ℝ}
    (hb : b ≤ α / 64 * S l) :
    Real.exp b ≤ cutoff α S l ^ (-(1 / 16) : ℝ) := by
  rw [cutoff, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp]
  linarith

/-- The far-future comparison expressed in the same notation. -/
theorem inv_cutoff_future (α : ℝ) (S : ℕ → ℝ) (l : ℕ) :
    Real.exp (α * S l / 16) = cutoff α S l ^ (-(1 / 4) : ℝ) := by
  rw [cutoff, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- A single reserve for the value and for its variation. Here `r`
bounds one far-past product exponent per unit of long wait. The term
`b` is the full backward damping exponent. -/
theorem past_reserve {h s r b : ℝ} (hμ : 0 < μ) (hα : α = μ / 4)
    (hC : 0 < C₀) (hh : 0 ≤ h) (hs : s ≤ 2 * h)
    (hr : r ≤ α / 64) (hb : b ≤ α / 64 * s) (hlog : Real.log C₀ ≤ α * h) :
    C₀ * Real.exp (-2 * μ * h + 2 * r * h + b) ≤ Real.exp (-(3 / 2) * μ * h) := by
  conv_lhs => lhs; rw [← Real.exp_log hC]
  rw [← Real.exp_add, Real.exp_le_exp]
  subst α
  linarith only [hlog, hb, mul_le_mul_of_nonneg_right hr hh, mul_le_mul_of_nonneg_left hs hμ.le,
    mul_nonneg hμ.le hh]

theorem short_le_prev_long {S H : ℕ → ℝ}
    (ha : 1 < a) (ha' : a ≤ 2) (hθ : θ < 1)
    (hS0 : ∀ j, 0 ≤ S j) (hSH : ∀ j, S j ≤ H j)
    (hS : ∀ j, S (j + 1) ≤ a ^ θ * S j) {l : ℕ} (hl : 1 ≤ l) :
    S l ≤ 2 * H (l - 1) := by
  have h := hS (l - 1)
  rw [Nat.sub_add_cancel hl] at h
  have hpow : a ^ θ ≤ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha.le hθ.le
  exact h.trans (mul_le_mul (hpow.trans ha') (hSH _) (hS0 _) (by norm_num))

/-- With `K` already chosen, the exponential margin is uniform over all
labels with `l ≥ 1` and over every finite subinterval of the past. The
prepared contraction itself is a separate, dynamical estimate. -/
theorem past_reserve_eventually {𝒰 ℋ 𝒮 : ℝ → ℕ → ℝ} {K : ℕ} {C₁ d β : ℝ}
    (ha : 1 < a) (ha' : a ≤ 2) (hθ : θ < 1)
    (hμ : 0 < μ) (hα : α = μ / 4) (hC : 0 < C₀)
    (hK : C₁ * a⁻¹ ^ K ≤ α / 64) (hβ : β ≤ 1) (hd : 0 ≤ d)
    (hseq : ∀ᶠ R : ℝ in atTop, ∀ j, 1 ≤ 𝒰 R j ∧ 𝒰 R j ≤ 𝒮 R j ∧ 𝒮 R j ≤ ℋ R j ∧
      Real.log (freq R a j) ^ 2 ≤ 𝒮 R j ∧ 𝒮 R (j + 1) ≤ a ^ θ * 𝒮 R j)
    (hs : ∀ᶠ R : ℝ in atTop, Summable (fun j => ℋ R (j + 1) / freq R a j))
    (ht : Tendsto (fun R => ∑' j, ℋ R (j + 1) / freq R a j) atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ (F : Finset ℕ) (J : ℕ → ℕ) (D : ℕ → ℝ) (l : ℕ) (g : ℝ),
      1 ≤ l → 0 ≤ g → 1 + g ≤ 𝒰 R l →
      (∀ j, ((F.filter (fun s => J s = j)).card : ℝ) ≤ C * ℋ R (j + 1)) →
      (∀ s ∈ F, D s ≤ d) →
      C₀ * Real.exp
        (-2 * μ * ℋ R (l - 1) + 2 * (C₁ * a⁻¹ ^ K) * ℋ R (l - 1) +
         (∑ s ∈ F, Real.sqrt β * g / freq R a (J s) * D s)) ≤
      Real.exp (-(3 / 2) * μ * ℋ R (l - 1)) := by
  have hα0 : 0 < α := hα.symm ▸ div_pos hμ (by norm_num : (0 : ℝ) < 4)
  have hsum := damping_sum_small (𝒰 := 𝒰) (𝒮 := 𝒮) ha hβ hd
    (hseq.mono fun _ h j => ⟨(h j).1, (h j).2.1⟩) hs ht C
    (div_pos hα0 (by norm_num : (0 : ℝ) < 64))
  have hlarge := short_large (𝒮 := 𝒮) ha
    (hseq.mono fun _ h j => (h j).2.2.2.1) (Real.log C₀ / α)
  filter_upwards [hseq, hsum, hlarge] with R h hsum' hlarge'
  intro F J D l g hl hg0 hg hcount hD
  have hs0 (j : ℕ) := (zero_le_one.trans (h j).1).trans (h j).2.1
  have hh0 (j : ℕ) := (hs0 j).trans (h j).2.2.1
  have hcomp := short_le_prev_long ha ha' hθ hs0 (fun j => (h j).2.2.1)
    (fun j => (h j).2.2.2.2) hl
  have hlog := (div_le_iff₀' hα0).mp ((hlarge' (l - 1)).trans (h _).2.2.1)
  exact past_reserve hμ hα hC (hh0 _) hcomp hK (hsum' F J D l g hg0 hg hcount hD) hlog

end Damping.Waits
