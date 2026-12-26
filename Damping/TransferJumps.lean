module

public import Damping.TransferFar

@[expose] public section

/-!
# Fast-action estimates at the nodes

Physical derivatives in different time units cannot be compared directly.
The two readings at a node use a common frequency `ω`, while the scaled
values `ρ` and `g = dc/dτ` may differ even along an exact orbit. The jump
cost below uses the difference of `g / ρ`.
-/

noncomputable section
namespace Damping.Transfer

variable {m L r s g h ρ σ x y : ℝ}

theorem time_unit_cancel {ω freq γ : ℝ} (hfreq : freq ≠ 0) :
    (γ / freq) / (ω / freq) = γ / ω := by
  rw [div_div_div_cancel_right₀ hfreq]

theorem corrected_time_independent (e : g / ρ = h / σ) :
    corrected ρ r g x y = corrected σ r h x y := by
  unfold corrected corr
  rw [div_right_comm g _ ρ, div_right_comm h _ σ, e]

theorem action_nonneg (hr : 0 < r) : 0 ≤ action r x y := by
  unfold action
  positivity

theorem action_growth (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s) :
    action s x y ≤ (1 + |s-r|/m) * action r x y := by
  have hr' := hm.trans_le hr
  have hs' := hm.trans_le hs
  have h₁ : s ≤ (1 + |s-r|/m)*r := by
    rw [add_mul, one_mul]
    have he := mul_le_mul_of_nonneg_left hr (div_nonneg (abs_nonneg (s-r)) hm.le)
    rw [div_mul_cancel₀ _ hm.ne'] at he
    linarith [le_abs_self (s-r)]
  have h₂ : r ≤ (1 + |s-r|/m)*s := by
    rw [add_mul, one_mul]
    have he := mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg (s-r)) hm.le)
    rw [div_mul_cancel₀ _ hm.ne'] at he
    linarith [neg_le_abs (s-r)]
  unfold action
  rw [mul_add, ← mul_assoc _ r]
  refine add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)) ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hs' hr']
  convert mul_le_mul_of_nonneg_left h₂ (sq_nonneg y) using 1
  ring

theorem jump_sqrt (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s) :
    |s-r| ≤ |s^2-r^2| / (2*m) := by
  rw [le_div_iff₀ (by positivity), sq_sub_sq, abs_mul, abs_of_pos (show 0 < s+r by linarith)]
  have hh := mul_le_mul_of_nonneg_left (show 2*m ≤ s+r by linarith) (abs_nonneg (s-r))
  simpa only [mul_comm] using hh

theorem jump_cube (hr : 0 ≤ r) (hs : 0 ≤ s) (hrL : r ≤ L) (hsL : s ≤ L) :
    |s^3-r^3| ≤ 3*L^2*|s-r| := by
  rw [show s^3-r^3 = (s^2+s*r+r^2)*(s-r) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ s^2+s*r+r^2 by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  nlinarith [mul_le_mul hsL hrL hr (hs.trans hsL)]

/-- Estimate the change in the coefficient of the shear product. -/
theorem corr_jump (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s) (hrL : r ≤ L)
    (hsL : s ≤ L) (hfast : |corr r g / ρ| ≤ 1) :
    |corr s h / σ - corr r g / ρ| ≤
      (|h/σ - g/ρ| + 2*(3*L^2*|s-r|)) / (2*m^3) := by
  have hr' := hm.trans_le hr
  have hs' := hm.trans_le hs
  have eq : corr s h / σ - corr r g / ρ =
      ((h/σ - g/ρ) - corr r g / ρ * (2 * (s^3-r^3))) / (2*s^3) := by
    unfold corr
    rw [div_right_comm h _ σ, div_right_comm g _ ρ]
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos (show 0 < 2*s^3 by positivity)]
  refine (div_le_div_of_nonneg_right (b := |h/σ - g/ρ| + 2*(3*L^2*|s-r|)) ?_ (by positivity)).trans (by gcongr)
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (mul_le_of_le_one_left (by positivity) hfast).trans
    (mul_le_mul_of_nonneg_left (jump_cube hr'.le hs'.le hrL hsL) (by norm_num))

/-- Explicit relative cost of a node, in terms of the jump in `c` and
the jump in `(dc/dτ)/ρ`. Both are independent of time units. -/
def jumpCost (m L δc δg : ℝ) :=
  2 * (δc / (2*m) / m) + (δg + 2*(3*L^2*(δc / (2*m)))) / (2*m^3)

theorem corrected_jump (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ s)
    (hrL : r ≤ L) (hsL : s ≤ L) (hρ : 0 < ρ) (hfast : |corr r g| ≤ ρ) :
    corrected σ s h x y ≤
      Real.exp (jumpCost m L |s^2-r^2| |h/σ-g/ρ|) * corrected ρ r g x y := by
  have hr' := hm.trans_le hr
  have h0 := action_nonneg (x := x) (y := y) hr'
  have h1 := (corrected_bounds (x := x) (y := y) hr' hρ hfast).1
  have h2 : 0 ≤ corrected ρ r g x y := (div_nonneg h0 (by norm_num)).trans h1
  have h3 := (show |x*y| ≤ action r x y / 2 by
    linarith [two_mul_abs_le_action (x := x) (y := y) hr']).trans h1
  have h4 : |corr r g / ρ| ≤ 1 := by rw [abs_div, abs_of_pos hρ]; exact (div_le_one hρ).2 hfast
  have h5 : |corr s h / σ - corr r g / ρ| ≤
      (|h/σ - g/ρ| + 2*(3*L^2*(|s^2-r^2| / (2*m)))) / (2*m^3) := by
    refine (corr_jump hm hr hs hrL hsL h4).trans ?_
    gcongr
    exact jump_sqrt hm hr hs
  have h6 := mul_le_mul h5 h3 (abs_nonneg _) ((abs_nonneg _).trans h5)
  rw [← abs_mul] at h6
  have h7 := (le_abs_self _).trans h6
  have h8 := mul_le_mul (div_le_div_of_nonneg_right (jump_sqrt hm hr hs) hm.le)
    (show action r x y ≤ 2 * corrected ρ r g x y by linarith) h0 (by positivity)
  have h9 := action_growth (x := x) (y := y) hm hr hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h2)
  unfold jumpCost
  have h10 : corrected σ s h x y = corrected ρ r g x y +
      (action s x y - action r x y) + (corr s h / σ - corr r g / ρ) * (x*y) := by
    unfold corrected
    ring
  rw [h10]
  linarith only [h7, h8, h9]



/-- Changes of generation preserve the ratio of scaled damping to frequency. -/
theorem shear_ratio {ω freq β γ : ℝ} (hfreq : freq ≠ 0) :
    (Real.sqrt β * γ / freq) / (ω / freq) = Real.sqrt β * γ / ω :=
  time_unit_cancel hfreq

/-- The triangular shear has a uniform comparison with the Euclidean norm. -/
theorem shear_bounds {x v k : ℝ} (hk : |k| ≤ 1) :
    (x^2+v^2)/3 ≤ x^2+(v+k*x)^2 ∧ x^2+(v+k*x)^2 ≤ 3*(x^2+v^2) := by
  have hs : (k*x)^2 ≤ x^2 := by
    rw [mul_pow]
    have h₀ : k ^ 2 ≤ 1 := by
      simpa using sq_le_sq.mpr (show |k| ≤ |(1:ℝ)| by simpa using hk)
    exact mul_le_of_le_one_left (sq_nonneg x) h₀
  constructor
  · linarith [sq_nonneg (v+2*k*x), sq_nonneg (v+k*x)]
  · linarith [sq_nonneg (v-k*x), sq_nonneg v]

/-- Uniform comparison of the corrected action to the physical coordinate norm.
Here `m` and `L` bound both r and 1/r. -/
theorem corrected_comparison {x v k : ℝ}
    (hk : |k| ≤ 1) (hm : 0 < m) (hr : m ≤ r) (hs : m ≤ 1/r)
    (hrL : r ≤ L) (hsL : 1/r ≤ L) (hρ : 0 < ρ) (hfast : |corr r g| ≤ ρ) :
    m/6*(x^2+v^2) ≤ corrected ρ r g x (v+k*x) ∧
    corrected ρ r g x (v+k*x) ≤ 9*L/2*(x^2+v^2) := by
  obtain ⟨hl, hu⟩ := corrected_bounds (x := x) (y := v+k*x) (hm.trans_le hr) hρ hfast
  obtain ⟨hl',hu'⟩ := shear_bounds (x := x) (v := v) hk
  unfold action at hl hu
  rw [show (v+k*x)^2/r = (1/r)*(v+k*x)^2 by ring] at hl hu
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left hl' hm.le,
      mul_le_mul_of_nonneg_right hr (sq_nonneg x),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (v+k*x))]
  · linarith only [hu, mul_le_mul_of_nonneg_left hu' (hm.le.trans (hr.trans hrL)),
      mul_le_mul_of_nonneg_right hrL (sq_nonneg x),
      mul_le_mul_of_nonneg_right hsL (sq_nonneg (v+k*x))]

end Damping.Transfer
