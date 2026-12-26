module

public import Kirchhoff.Cascade.Factors
public import Kirchhoff.Cascade.Frequencies
public import Kirchhoff.Cascade.Gaussian

@[expose] public section

/-!
# Choosing the width before the periodic factors

The comparison constants `L,U` bound the entire original factor box. The
constants `M,C` come from the propagation estimates on this box. A single
width works for all the frequency perturbations subsequently chosen in
the box and all admissible integer magnifications.
-/

noncomputable section

namespace Kirchhoff.Cascade.Frequencies

open Filter

/-- A common coefficient for both geometric frequency bounds. -/
def scaleBound (L U : ℝ) : ℝ := max (2 / L) (3 * U / 2)

variable {R K : ℕ} {a α L U M C : ℝ} {Ω : Label → ℝ}

theorem scaleBound_pos (hL : 0 < L) (U : ℝ) : 0 < scaleBound L U :=
  lt_of_lt_of_le (by positivity : 0 < 2 / L) (le_max_left _ _)

/-- Simultaneous numerical requirements on the width. -/
structure Width (a α L U M C : ℝ) (K : ℕ) : Prop where
  one : 1 ≤ K
  separated : ∀ i j : ℕ, i + K ≤ j → 2 * (U * a ^ i) < L * a ^ j
  high : 2 * M ^ 4 * scaleBound L U * (a⁻¹) ^ K ≤ 1
  small : C * (1 + (K : ℝ)) ^ 2 * (a⁻¹) ^ K ≤ α / 16

/-- These conditions are compatible with all further lower bounds on the width.
In particular the periodic factor list and the waiting schedule can be chosen
strictly after the width. -/
theorem eventually_width (ha : 1 < a) (hα : 0 < α) (hL : 0 < L) (_hU : 0 < U)
    (_hM : 0 < M) (hC : 0 < C) :
    ∀ᶠ K : ℕ in atTop, Width a α L U M C K := by
  obtain ⟨K₀, hK₀, hsep⟩ := Factors.exists_width ha hL U
  have ha0 := zero_lt_one.trans ha
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ a⁻¹) (inv_lt_one_of_one_lt₀ ha)).const_mul
      (2 * M ^ 4 * scaleBound L U)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop K₀, ht.eventually_le_const zero_lt_one,
    Gaussian.choose_band hC hα ha] with K hK hh hs
  exact ⟨hK₀.trans hK, fun i j hij => hsep i j (by omega), hh, hs⟩

namespace Admissible

variable (h : Admissible R Ω)
include h

theorem rho_pos (ha : 0 < a) (j : ℕ) (i : Label) : 0 < ρ R Ω a j i := by
  have hR := h.pos
  have hω := h.positive i
  unfold ρ
  positivity

/-- Reciprocal-frequency bound used in the high-frequency past. -/
theorem past_bound (ha : 0 < a) (hL : 0 < L) {i : Label} {j : ℕ}
    (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1) (hj : j ≤ i.1) :
    (ρ R Ω a j i)⁻¹ ≤ scaleBound L U * (a⁻¹) ^ (i.1 - j) := by
  have hb := (h.scaled_shape ha j i hl hu).1
  calc
    _ ≤ (L / 2 * (a ^ i.1 / a ^ j))⁻¹ := inv_anti₀ (by positivity) hb
    _ = 2 / L * (a⁻¹) ^ (i.1 - j) := by
      rw [inv_pow, pow_sub₀ _ ha.ne' hj, ← div_eq_mul_inv (a^i.1) (a^j), mul_inv, inv_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Direct frequency bound used in the low-frequency future. -/
theorem future_bound (ha : 0 < a) {i : Label} {j : ℕ}
    (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1) (hj : i.1 ≤ j) :
    ρ R Ω a j i ≤ scaleBound L U * (a⁻¹) ^ (j - i.1) := by
  refine (h.scaled_shape ha j i hl hu).2.trans ?_
  rw [inv_pow, pow_sub₀ _ ha.ne' hj, ← div_eq_mul_inv (a^j) (a^i.1), inv_div]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The high-frequency action estimate is valid outside the chosen past band. -/
theorem high_past (ha : 1 < a) (hL : 0 < L) (width : Width a α L U M C K)
    {i : Label} {j : ℕ} (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1)
    (hj : j + K ≤ i.1) :
    2 * M ^ 4 ≤ ρ R Ω a j i := by
  have ha0 := zero_lt_one.trans ha
  have hb := h.past_bound ha0 hL hl hu (by omega : j ≤ i.1)
  have he := pow_le_pow_of_le_one (by positivity : 0 ≤ a⁻¹)
    (inv_lt_one_of_one_lt₀ ha).le (show K ≤ i.1 - j by omega)
  have hc := hb.trans (mul_le_mul_of_nonneg_left he (scaleBound_pos hL U).le)
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * M ^ 4)
  rw [← div_eq_mul_inv, ← mul_assoc] at hm
  have heq := (div_le_iff₀ (h.rho_pos ha0 j i)).mp (hm.trans width.high)
  simpa only [one_mul] using heq

/-- Positive lower and upper bounds for all frequencies within a fixed number
of generations of the edge. This compact interval can grow with the width. -/
theorem near_bound (ha : 1 ≤ a) (hL : 0 < L) (hU : 0 < U)
    {i : Label} {j : ℕ} (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1)
    (hj : j ≤ i.1 + K) (hi : i.1 ≤ j + K) :
    L / 2 * (a⁻¹) ^ K ≤ ρ R Ω a j i ∧ ρ R Ω a j i ≤ (3 * U / 2) * a ^ K := by
  have ha0 := zero_lt_one.trans_le ha
  obtain ⟨hl',hu'⟩ := h.scaled_shape ha0 j i hl hu
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hl'
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_add]
    exact pow_le_pow_right₀ ha hj
  · refine hu'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_le_iff₀ (by positivity), ← pow_add, add_comm K j]
    exact pow_le_pow_right₀ ha hi

/-- Uniform bounds for active frequencies, with no dependence on the width. -/
theorem active_bound (ha : 1 ≤ a) (hL : 0 < L) (hU : 0 < U)
    {i : Label} {m : ℕ} (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1)
    (hi : i ∈ activeAt m) :
    L / 2 ≤ ρ R Ω a (m / 4) i ∧ |ρ R Ω a (m / 4) i| ≤ 3 * U / 2 * a := by
  have ha0 := zero_lt_one.trans_le ha
  have hgen := mem_active_generation hi
  obtain ⟨hl',hu'⟩ := h.scaled_shape ha0 (m / 4) i hl hu
  rw [abs_of_pos (h.rho_pos ha0 _ _)]
  constructor
  · exact le_trans (le_mul_of_one_le_right (by positivity)
      ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ ha (by omega)))) hl'
  · refine hu'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_le_iff₀ (by positivity), mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ ha (by omega)

/-- The comparison constant for all slow labels can be fixed at the outset. -/
theorem slow_bound (ha : 1 ≤ a) (hU : 0 < U) {i : Label} {j : ℕ}
    (hl : L * a ^ i.1 ≤ Ω i) (hu : Ω i ≤ U * a ^ i.1) (hj : i.1 ≤ j) :
    |ρ R Ω a j i| ≤ 3 * U / 2 := by
  have ha0 := zero_lt_one.trans_le ha
  rw [abs_of_pos (h.rho_pos ha0 _ _)]
  exact (h.scaled_shape ha0 j i hl hu).2.trans (mul_le_of_le_one_right
    (by positivity) ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ ha hj)))

end Admissible

end Kirchhoff.Cascade.Frequencies
