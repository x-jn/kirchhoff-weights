module

public import Damping.PowersPrefixes

@[expose] public section

/-!
# A single initial exponential moment on the string

Smoothness supplies the missing powers of the frequency. The transfer
to the graph energy costs only half the exponential radius, even for
weights that grow more slowly than the logarithm.
-/

noncomputable section

open Set Real Filter MeasureTheory

namespace Damping.String

variable {a b : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {γ φ : ℝ → ℝ} {T r : ℝ}

private theorem half_radius {x : ℝ} (hx : 1 ≤ x) (r y a b : ℝ) :
    x * exp (r/2*y) * (x^2*a^2+b^2) ≤
      exp (r*y) * (a^2+b^2) + x^6 * (a^2+b^2) := by
  have hx₀ := zero_lt_one.trans_le hx
  have he : exp (r/2*y)^2 = exp (r*y) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have h : x^3 * exp (r/2*y) ≤ x^6 + exp (r*y) := by
    rw [← he]
    nlinarith only [sq_nonneg (x^3 - exp (r/2*y)),sq_nonneg (x^3),
      sq_nonneg (exp (r/2*y))]
  calc
    _ ≤ x * exp (r/2*y) * (x^2*a^2 + x^2*b^2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hx))) (by positivity)
    _ = x^3 * exp (r/2*y) * (a^2+b^2) := by ring
    _ ≤ (x^6 + exp (r*y)) * (a^2+b^2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem hasData_of_one_moment (h₆ : Summable (fun n : ℕ => (n : ℝ)^6 *
    ((a n)^2 + (b n)^2)))
    (hw : Summable (fun n : ℕ => exp (r * φ n) * ((a n)^2 + (b n)^2))) :
    HasData Measure.count (fun n : ℕ => (n : ℝ)) (fun x => (r/2) * φ x) a b := by
  have hi : Summable (fun n : ℕ => (n : ℝ) * exp (r/2 * φ n) *
      ((n : ℝ)^2 * (a n)^2 + (b n)^2)) := by
    apply (hw.add h₆).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    exact half_radius (by exact_mod_cast hn) r (φ n) (a n) (b n)
  unfold HasData
  apply Integrable.integrableOn
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
  exact integrable_count_iff.mpr hi.norm

/-- A single radius without the graph factor is already impossible on
the divergent side for a solution with the full blow-up property. -/
theorem Solves.finite_of_one_moment (hs : Solves γ (Ico 0 T) a b u v)
    (hb : Blowup T u v) (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r)
    (hw : Summable (fun n : ℕ => exp (r * φ n) * ((a n)^2 + (b n)^2))) :
    Waits.criterion γ φ < ⊤ := by
  have hz := hs.zero_weight_of_blowup hb
  have h₆ := hz 1 one_pos (↑(6:ℕ)) (by positivity)
  simp only [mul_zero,exp_zero,one_mul,Real.rpow_natCast] at h₆
  have hd := (hz.implications ⟨monotoneOn_const,fun _ _ => le_rfl⟩).1
  by_contra h
  have hi := (Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr (not_lt_top_iff.mp h)
  exact hs.no_unique_global hb
    (dichotomy_positive hγ hφ hi Powers.string_law (measurable_of_countable _)
      Nat.cast_nonneg hd ⟨r/2,half_pos hr,hasData_of_one_moment h₆ hw⟩)

end Damping.String
