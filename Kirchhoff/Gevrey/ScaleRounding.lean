module

public import Kirchhoff.Gevrey.ScaleTol
public import Kirchhoff.Cascade.Frequencies

@[expose] public section

/-!
# Integer frequency scale and the two error budgets

A single rounding scale works for all labels and all truncations. In
generation time the error can be estimated relative both to the squared
width of the active box and to the decreasing tolerance.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Filter
open Cascade (Label)
open Cascade.Frequencies (Admissible ρ)

variable {a U P η δ : ℝ} {J R : ℕ} {Ω : Label → ℝ}

/-- The integer scale for the actual sine modes. -/
def scale (J : ℕ) : ℕ := Cascade.Frequencies.scale 1 J

theorem scale_ge (J : ℕ) : exp (4 * J) ≤ (scale J : ℝ) := by
  simpa only [scale, mul_one] using Cascade.Frequencies.scale_ge 1 J

theorem rounding_tol (ha : 0 < a) (h : Admissible R Ω) (hR : exp (4 * J) ≤ (R:ℝ))
    (j : ℕ) (i : Label) :
    |ρ R Ω a j i - Ω i / a^j| ≤ eps J ^ 3 / 2 * tol a J j := by
  apply (h.scaled_rounding ha j i).trans
  have hu : 2 * exp (4 * J) * a^j ≤ 2 * R * a^j := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (by positivity)
  apply (one_div_le_one_div_of_le (by positivity) hu).trans_eq
  rw [tol, show eps J ^ 3 / 2 * (eps J * (a^j)⁻¹) = eps J ^ 4 / 2 * (a^j)⁻¹ by ring,
    eps_pow, Nat.cast_ofNat, neg_mul, Real.exp_neg]
  field_simp

theorem rounding_box (ha : 1 < a) (h : Admissible R Ω) (hR : exp (4 * J) ≤ (R:ℝ))
    (j : ℕ) (i : Label) :
    |ρ R Ω a j i - Ω i / a^j| ≤ eps J ^ 2 / 2 * eps J ^ 2 := by
  have hp := eps_pos J
  apply (rounding_tol (zero_lt_one.trans ha) h hR j i).trans
  apply (mul_le_mul_of_nonneg_left (tol_le_eps ha J j)
    (by positivity : 0 ≤ eps J ^ 3 / 2)).trans_eq
  ring

theorem eventually_rounding (ha : 1 < a) (hP : 0 < P) (hη : 0 < η)
    (hΩ : ∀ i : Label, P * a ^ i.1 ≤ Ω i)
    (hsep : ∀ i j : Label, i ≠ j → η * max (Ω i) (Ω j) ≤ |Ω i - Ω j|)
    (hδ : 0 < δ) :
    ∀ᶠ J : ℕ in atTop, ∀ R : ℕ, exp (4 * J) ≤ (R:ℝ) →
      Admissible R Ω ∧ ∀ (j : ℕ) (i : Label),
        |ρ R Ω a j i - Ω i / a^j| ≤ δ * tol a J j ∧
        |ρ R Ω a j i - Ω i / a^j| ≤ δ * eps J ^ 2 := by
  have ha' := zero_lt_one.trans ha
  have hs := Cascade.Frequencies.eventually_admissible ha.le hP hη zero_lt_one hΩ hsep
  simp only [mul_one] at hs
  filter_upwards [hs, eps_tendsto.eventually_le_const hδ] with J hJ he R hR
  have h := hJ R hR
  have hp := eps_pos J
  have h₂ : eps J ^ 2 / 2 ≤ δ := by
    linarith only [hp, he, pow_le_of_le_one hp.le (eps_le_one J) (by decide : 2 ≠ 0)]
  have h₃ : eps J ^ 3 / 2 ≤ δ := by
    linarith only [hp, he, pow_le_of_le_one hp.le (eps_le_one J) (by decide : 3 ≠ 0)]
  exact ⟨h, fun j i => ⟨(rounding_tol ha' h hR j i).trans
    (mul_le_mul_of_nonneg_right h₃ (tol_pos ha' J j).le),
    (rounding_box ha h hR j i).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))⟩⟩

theorem scaled_abs (ha : 1 < a) (h : Admissible R Ω)
    (hΩ : ∀ i : Label, Ω i ≤ U * a ^ i.1) (j : ℕ) (i : Label) :
    |ρ R Ω a j i| ≤ (3 * U / 2) * (a ^ i.1 / a ^ j) := by
  have ha' := zero_lt_one.trans ha
  have hn : 0 ≤ ρ R Ω a j i := by unfold ρ; positivity
  rw [abs_of_nonneg hn]
  exact (h.scaled_shape (L := Ω i / a ^ i.1) ha' j i
    (by rw [div_mul_cancel₀ _ (by positivity)]) (hΩ i)).2

theorem scaled_abs_le (ha : 1 < a) (h : Admissible R Ω) (hU : 0 < U)
    (hΩ : ∀ i : Label, Ω i ≤ U * a ^ i.1) (j : ℕ) (i : Label) :
    |ρ R Ω a j i| ≤ (3 * U / 2) * a ^ i.1 := by
  have ha' := zero_lt_one.trans ha
  exact (scaled_abs ha h hΩ j i).trans (mul_le_mul_of_nonneg_left
    (div_le_self (by positivity) (one_le_pow₀ ha.le)) (by positivity))

#print axioms eventually_rounding

end Kirchhoff.Gevrey.Scale
