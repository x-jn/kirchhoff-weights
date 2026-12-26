module

public import Kirchhoff.Gevrey.Shift

@[expose] public section

/-!
# Spectral weight on each geometric frequency window

A fixed power of the shifted logarithm produces the same scale as
the generation profile. The comparison permits a bounded rounding
factor, uniformly over the entire positive spectrum.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real
open FarSum (profile)

variable {a U V x : ℝ} {j : ℕ}

def phi (p x : ℝ) := x / log (exp 1 + x) ^ p

/-- Comparison of log(e+x) with the shifted generation number. -/
theorem log_compare {L : ℝ} (ha : 1 < a) (hL : 0 < L) (hV : 0 < V) (hU : 0 < U)
    (hl : V * a^j ≤ x) (hu : x ≤ U * a^j) :
    L+j ≤ (L + (1+|log V|)/log a) * log (exp 1 + x) ∧
    log (exp 1 + x) ≤ (log (exp 1 + U) / L + log a) * (L+j) := by
  have ha' := zero_lt_one.trans ha
  have hx := (mul_pos hV (pow_pos ha' j)).trans_le hl
  have hlog := Real.log_pos ha
  have hZ : 1 ≤ log (exp 1 + x) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hx.le)
  have hU' : 1 ≤ log (exp 1 + U) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right hU.le)
  constructor
  · have hv := Real.log_le_log (mul_pos hV (pow_pos ha' j))
      (hl.trans (le_add_of_nonneg_left (Real.exp_pos 1).le))
    rw [Real.log_mul hV.ne' (by positivity), Real.log_pow] at hv
    rw [add_mul]
    apply add_le_add (le_mul_of_one_le_right hL.le hZ)
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
    linarith only [hv, neg_le_abs (log V), le_mul_of_one_le_right (abs_nonneg (log V)) hZ]
  · have hw : exp 1 + x ≤ (exp 1 + U) * a^j := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ ha.le)) hu
    have hv := Real.log_le_log (by positivity) hw
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hv
    rw [add_mul, mul_add, div_mul_cancel₀ _ hL.ne']
    linarith only [hv, mul_nonneg (div_nonneg (zero_le_one.trans hU') hL.le)
      (Nat.cast_nonneg (α := ℝ) j), mul_pos hlog hL]

variable {L : Shift}

/-- A comparison for all frequencies in the prescribed windows, including
the finitely many low labels and the exact ceiling errors. -/
theorem phi_compare_of_bounds (ha : 1 < a) (hL : 0 < L.x)
    {J : ℕ} {H : ℕ → ℝ} (hlow : ∀ j, (J:ℝ)^2 * a^j * profile L j ≤ H j)
    (hup : ∀ j, H j ≤ 2 * (J:ℝ)^2 * a^j * profile L j)
    (hJ : 1 ≤ J) (hV : 0 < V) (hU : 0 < U) :
    ∃ c > 0, ∃ C > 0, ∀ (j : ℕ) (x : ℝ), V * a^j ≤ x → x ≤ U * a^j →
      c * H j ≤ phi L.p x ∧ phi L.p x ≤ C * H j := by
  let D := log (exp 1 + U) / L.x + log a
  let F := L.x + (1+|log V|)/log a
  have ha' := zero_lt_one.trans ha
  have hlog := Real.log_pos ha
  have hp : 0 < log (exp 1 + U) := by
    apply Real.log_pos
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).trans (lt_add_of_pos_right _ hU)
  have hD : 0 < D := by unfold D; positivity
  have hF : 0 < F := by unfold F; positivity
  have hJ' : 0 < J := hJ
  refine ⟨V / (2 * (J:ℝ)^2 * L.x^L.p * D^L.p), by positivity,
    U * F^L.p / ((J:ℝ)^2 * L.x^L.p), by positivity, ?_⟩
  intro j x hl hu
  have hx := (mul_pos hV (pow_pos ha' j)).trans_le hl
  obtain ⟨hs, ht⟩ := log_compare ha hL hV hU hl hu
  have hs' : (L.x+j)/F ≤ log (exp 1+x) := by rw [div_le_iff₀ hF, mul_comm]; exact hs
  have hz := (div_pos (show 0 < L.x+j by positivity) hF).trans_le hs'
  constructor
  · calc
      _ ≤ V / (2 * (J:ℝ)^2 * L.x^L.p * D^L.p) *
          (2 * (J:ℝ)^2 * a^j * profile L j) :=
        mul_le_mul_of_nonneg_left (hup j) (by positivity)
      _ = V * a^j / (D * (L.x+j))^L.p := by
        rw [profile, Real.div_rpow hL.le (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        field_simp
      _ ≤ V * a^j / log (exp 1+x)^L.p :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.rpow_le_rpow hz.le ht L.pos.le)
      _ ≤ phi L.p x := div_le_div_of_nonneg_right hl (by positivity)
  · calc
      phi L.p x ≤ U * a^j / log (exp 1+x)^L.p := div_le_div_of_nonneg_right hu (by positivity)
      _ ≤ U * a^j / ((L.x+j)/F)^L.p :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow (by positivity) hs' L.pos.le)
      _ = U * F^L.p / ((J:ℝ)^2 * L.x^L.p) * ((J:ℝ)^2 * a^j * profile L j) := by
        rw [profile, Real.div_rpow hL.le (by positivity),
          Real.div_rpow (by positivity) hF.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow j) (by positivity)

#print axioms log_compare
#print axioms phi_compare_of_bounds

end Kirchhoff.Gevrey.Scale
