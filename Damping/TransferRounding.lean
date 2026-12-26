module

public import Damping.TransferWindow
public import Kirchhoff.Cascade.Exclusions
public import Kirchhoff.Cascade.Frequencies

@[expose] public section

/-!
# Normalization of the frequency error

The tolerance is absolute before scaling. It therefore applies both
to the rounding in the Dirichlet spectrum and to bounded errors in a
relatively dense spectral set.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Unified.Stage Damping.Waits

variable {p : ℕ} [NeZero p] {a R f g J : ℝ} {b : Values p} {ω : Label → ℝ}
    {U S H : ℕ → ℝ}

theorem relative_error (h : Schedule a R U S H) (hJ : 0 ≤ J)
    (ho : ∀ i, |ω i - R * Ω a f g b i| ≤ J) (l : ℕ) (i : Label) :
    |relative a R (l/4) ω i - localFreq a f g b l i| ≤ J * err U R a (l/4) := by
  have hu := freq_pos h.rpos h.apos (l/4)
  have hr := h.rpos
  have ha := h.apos
  have hd : relative a R (l/4) ω i - localFreq a f g b l i =
      (ω i - R * Ω a f g b i) / freq R a (l/4) := by
    unfold relative localFreq freq
    field_simp
  rw [hd,abs_div,abs_of_pos hu,err,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((ho i).trans (le_mul_of_one_le_right hJ (h.one _))) hu.le

theorem rounding_bound {N : ℕ} (h : Frequencies.Admissible N (Ω a f g b))
    (hJ : 1 ≤ J) (ho : ∀ i, ω i = (Frequencies.ω N (Ω a f g b) i : ℝ)) :
    ∀ i, |ω i - N * Ω a f g b i| ≤ J := by
  intro i
  rw [ho]
  exact (h.rounding i).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans hJ)

end Damping.Transfer.Modal

