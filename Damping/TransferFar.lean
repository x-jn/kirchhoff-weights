module

public import Damping.TransferBasic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# The far-past energy

A time-independent shear `y = v + k*x` after exponential reduction gives
`x' = ρ*y`, `y' = -ρ*r^2*x`, with `r = √(c-k^2)`.
It is important that `k` does not change at generation boundaries.
-/

noncomputable section
namespace Damping.Transfer

def action (r x y : ℝ) := r*x^2 + y^2/r
def corr (r g : ℝ) := g / (2*r^3)
def corrRate (r g h : ℝ) := h / (2*r^3) - 3*g^2 / (4*r^5)
def corrected (ρ r g x y : ℝ) := action r x y + corr r g / ρ * (x*y)

variable {I : Set ℝ} {ρ k t a b M : ℝ} {c x y v r g : ℝ → ℝ}

/-- The cancellation before differentiating the correction coefficient. -/
theorem action_deriv {u : ℝ} (hρ : ρ ≠ 0) (hr : 0 < r t)
    (hrd : HasDerivWithinAt r (u / (2*r t)) I t)
    (hx : HasDerivWithinAt x (ρ*y t) I t)
    (hy : HasDerivWithinAt y (-ρ*(r t)^2*x t) I t) :
    HasDerivWithinAt (fun s => action (r s) (x s) (y s))
      (-(corr (r t) u / ρ) * (ρ*y t*y t + x t*(-ρ*(r t)^2*x t))) I t := by
  unfold action corr
  convert (hrd.mul (hx.pow 2)).add ((hy.pow 2).div hrd hr.ne') using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem corr_deriv {h : ℝ} (hr : 0 < r t)
    (hrd : HasDerivWithinAt r (g t / (2*r t)) I t)
    (hg : HasDerivWithinAt g h I t) :
    HasDerivWithinAt (fun s => corr (r s) (g s)) (corrRate (r t) (g t) h) I t := by
  unfold corr corrRate
  convert hg.div ((hrd.fun_pow 3).const_mul 2) (by positivity) using 1
  field_simp
  ring

/-- Exact derivative of the corrected action for a damped, reduced mode. -/
theorem ReducedAt.corrected_deriv {d h : ℝ}
    (hz : ReducedAt I ρ d c x v t) (hd : d = ρ*k)
    (hρ : ρ ≠ 0) (hc : HasDerivWithinAt c (g t) I t)
    (hg : HasDerivWithinAt g h I t) (hpos : 0 < c t - k^2) :
    HasDerivWithinAt
      (fun s => corrected ρ (Real.sqrt (c s - k^2)) (g s) (x s) (v s + k*x s))
      (corrRate (Real.sqrt (c t - k^2)) (g t) h / ρ * (x t * (v t + k*x t))) I t := by
  let w := fun s => Real.sqrt (c s - k^2)
  have hw : 0 < w t := Real.sqrt_pos.2 hpos
  have hw' : HasDerivWithinAt w (g t / (2*w t)) I t := (hc.sub_const (k^2)).sqrt hpos.ne'
  obtain ⟨hx, hy⟩ := hz.shear hd
  rw [← show (w t)^2 = c t - k^2 from Real.sq_sqrt hpos.le] at hy
  have ha := action_deriv hρ hw hw' hx hy
  have hb := ((corr_deriv hw hw' hg).div_const ρ).mul (hx.mul hy)
  unfold corrected
  convert ha.add hb using 1
  simp only [Pi.mul_apply]
  dsimp only [w]
  ring

theorem two_mul_abs_le_action {r x y : ℝ} (hr : 0 < r) :
    2*|x*y| ≤ action r x y := by
  unfold action
  rw [abs_mul, add_comm, ← sub_le_iff_le_add, le_div_iff₀ hr]
  have hh := sq_nonneg (r*|x| - |y|)
  rw [sub_sq, mul_pow, sq_abs, sq_abs] at hh
  linarith

/-- A relative bound on the correction in the fast regime. -/
theorem corrected_bounds {r g x y : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hfast : |corr r g| ≤ ρ) :
    action r x y / 2 ≤ corrected ρ r g x y ∧
    corrected ρ r g x y ≤ 3 * action r x y / 2 := by
  have h : |corr r g / ρ * (x*y)| ≤ |x*y| := by
    rw [abs_mul, abs_div, abs_of_pos hρ]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hρ).2 hfast)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold corrected
  constructor <;> linarith [two_mul_abs_le_action (x := x) (y := y) hr]

theorem corr_bounds {r r₀ u h : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hu : |u| ≤ M) (hh : |h| ≤ M) :
    |corr r u| ≤ M / (2*r₀^3) ∧
    |corrRate r u h| ≤ M / (2*r₀^3) + 3*M^2 / (4*r₀^5) := by
  have hr' : 0 < r := lt_of_lt_of_le hr₀ hr
  have hM := (abs_nonneg u).trans hu
  constructor
  · unfold corr
    rw [abs_div, abs_of_pos (show 0 < 2*r^3 by positivity)]
    gcongr
  · unfold corrRate
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (show 0 < 2*r^3 by positivity)]
      gcongr
    · rw [abs_div, abs_of_pos (show 0 < 4*r^5 by positivity), abs_mul, abs_pow,
        abs_of_pos (show (0:ℝ) < 3 by norm_num)]
      gcongr

variable {h : ℝ → ℝ}

/-- The scalar integrating factor argument, valid also at the two endpoints. -/
theorem exp_control {F G : ℝ → ℝ} {L : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hF : ∀ t ∈ I, HasDerivWithinAt F (G t) I t)
    (hG : ∀ t ∈ I, G t ≤ L*F t) :
    F b ≤ Real.exp (L * (b-a)) * F a := by
  have hh (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun u => Real.exp (-L*u) * F u)
      (Real.exp (-L*t)*(-L)*F t + Real.exp (-L*t)*G t) I t := by
    have he : HasDerivWithinAt (fun u => Real.exp (-L*u)) (Real.exp (-L*t)*(-L)) I t := by
      simpa using ((hasDerivWithinAt_id (s := I) (x := t)).const_mul (-L)).exp
    exact he.mul (hF t ht)
  have anti : AntitoneOn (fun t => Real.exp (-L*t) * F t) I := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hI
      (fun t ht => (hh t ht).continuousWithinAt)
      (f' := fun t => Real.exp (-L*t)*(-L)*F t + Real.exp (-L*t)*G t)
      (fun t ht => (hh t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have hle := mul_le_mul_of_nonneg_left (hG t (interior_subset ht))
      (Real.exp_pos (-L*t)).le
    linarith
  have hbound := mul_le_mul_of_nonneg_left (anti ha hb hab) (Real.exp_pos (L*b)).le
  dsimp only at hbound
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show L*b + -L*b = 0 by ring, Real.exp_zero, one_mul,
    show L*b + -L*a = L*(b-a) by ring] at hbound
  exact hbound

/-- One complete arc in the fast regime. The growth exponent scales as 1/ρ. -/
theorem far_arc {d r₀ : ℝ}
    (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hz : ∀ t ∈ I, ReducedAt I ρ d c x v t) (hd : d = ρ*k)
    (hc : ∀ t ∈ I, HasDerivWithinAt c (g t) I t)
    (hg : ∀ t ∈ I, HasDerivWithinAt g (h t) I t)
    (hr₀ : 0 < r₀) (hpos : ∀ t ∈ I, r₀^2 ≤ c t - k^2)
    (hρ : 0 < ρ) (hfast : M / (2*r₀^3) ≤ ρ)
    (hu : ∀ t ∈ I, |g t| ≤ M) (hw : ∀ t ∈ I, |h t| ≤ M) :
    corrected ρ (Real.sqrt (c b - k^2)) (g b) (x b) (v b + k*x b) ≤
      Real.exp ((M / (2*r₀^3) + 3*M^2 / (4*r₀^5)) / ρ * (b-a)) *
        corrected ρ (Real.sqrt (c a - k^2)) (g a) (x a) (v a + k*x a) := by
  have hpositive (t : ℝ) (ht : t ∈ I) : 0 < c t - k^2 :=
    lt_of_lt_of_le (pow_pos hr₀ 2) (hpos t ht)
  refine exp_control hI ha hb hab (F := fun t =>
    corrected ρ (Real.sqrt (c t - k^2)) (g t) (x t) (v t+k*x t))
    (G := fun t => corrRate (Real.sqrt (c t - k^2)) (g t) (h t) / ρ *
      (x t * (v t+k*x t)))
    (fun t ht => (hz t ht).corrected_deriv hd hρ.ne' (hc t ht) (hg t ht) (hpositive t ht)) ?_
  intro t ht
  have hr := Real.sqrt_pos.mpr (hpositive t ht)
  have hrmin : r₀ ≤ Real.sqrt (c t - k^2) :=
    (Real.le_sqrt hr₀.le (hpositive t ht).le).2 (hpos t ht)
  obtain ⟨hR, hD⟩ := corr_bounds hr₀ hrmin (hu t ht) (hw t ht)
  have hL := (corrected_bounds (x := x t) (y := v t+k*x t) hr hρ (hR.trans hfast)).1
  have hxy : |x t * (v t+k*x t)| ≤
      corrected ρ (Real.sqrt (c t - k^2)) (g t) (x t) (v t+k*x t) := by
    linarith [two_mul_abs_le_action (x := x t) (y := v t+k*x t) hr]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos hρ]
  exact mul_le_mul (div_le_div_of_nonneg_right hD hρ.le) hxy (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans hD) hρ.le)

end Damping.Transfer
