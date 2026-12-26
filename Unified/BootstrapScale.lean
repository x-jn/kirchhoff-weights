module

public import Unified.BootstrapRadius
public import Unified.InverseDecay

@[expose] public section

/-!
# Uniform choices for the a priori bound

The threshold uses the fixed family of waits and the proposed large
radius. All edge lengths, integers in the proposal window and finite
stages remain free after this choice.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Weights.Inverse Filter

def allowance (L J : ℝ) := 1 / (1+(2+J)*L)

variable {a R α μ η L J H B D : ℝ} {U S₀ H₀ : ℕ → ℝ}

theorem allowance_pos (hL : 0 ≤ L) (hJ : 0 ≤ J) : 0 < allowance L J := by
  unfold allowance
  positivity

theorem allowance_le (hL : 0 ≤ L) (hJ : 0 ≤ J) (hH : 1 ≤ H) (hB : 0 ≤ B) :
    (2+J)*L*allowance L J ≤ budget H B ∧ 2*L*allowance L J ≤ budget H B := by
  have hh : 1 ≤ budget H B := by
    unfold budget
    exact le_add_of_nonneg_left (mul_nonneg (by linarith) hB)
  have h₁ : (2+J)*L*allowance L J ≤ budget H B := by
    apply le_trans _ hh
    rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨h₁, (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ) hL)
    (allowance_pos hL hJ).le).trans h₁⟩

structure Scale (a R α μ L J D : ℝ) (U S₀ H₀ : ℕ → ℝ) : Prop
    extends Schedule a R U S₀ H₀ where
  rate : 0 < α
  gap : α < μ
  size : total a R U H₀ * D ≤ 1
  internal : Truncation a R 0 α (allowance L J) U S₀
  external : Truncation a R α μ (allowance L J) U S₀

theorem scales {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hμ : α < μ) (hL : 0 ≤ L) (hJ : 0 ≤ J) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, Scale a R α μ L J D (𝒰 R) (𝒮 R) (ℋ R) := by
  have ht := h.total_tendsto.mul_const D
  rw [zero_mul] at ht
  have hp := allowance_pos hL hJ
  filter_upwards [h.schedules,ht.eventually_le_const zero_lt_one,
    h.truncation hα hp,h.truncation hμ hp] with R hs hd hi he
  exact ⟨hs,hα,hμ,hd,hi,he⟩

theorem Scale.control (h : Scale a R α μ L J D U S₀ H₀)
    (hD : 0 ≤ D) (p : ℕ → ℕ) (s : ℕ) :
    radius a R U S₀ H₀ p s * D ≤ 1 :=
  (mul_le_mul_of_nonneg_right (h.err_le _) hD).trans h.size

end Kirchhoff.Unified.Stage.Bootstrap
