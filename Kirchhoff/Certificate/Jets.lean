module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaled real derivatives for the second-order enclosure

The parameter `H` can be a signed step, or the positive reference length used
to estimate derivatives on a whole subinterval.  Nothing divides by `H`.
-/

noncomputable section

namespace Kirchhoff.Certificate

/-- The coefficient of degree `k` at time `t`, scaled to unit step. -/
def jet (H t : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  H ^ k * iteratedDeriv k f t / (k.factorial : ℝ)

/-- Coefficient of the formal Cauchy product, a finite sum for each degree. -/
def conv (x y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), x i * y (k-i)

/-- Stiffness coefficients for two base positions. -/
def stiffJet (β : ℝ) (x y : ℕ → ℝ) (k : ℕ) : ℝ :=
  conv x x k + conv y y k + (if k = 0 then β else 0)

/-- First variation of the stiffness in direction `(u,v)`. -/
def varJet (x y u v : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * (conv x u k + conv y v k)

open scoped ContDiff

@[simp] theorem jet_zero (H t : ℝ) (f : ℝ → ℝ) :
    jet H t f 0 = f t := by
  simp [jet]

@[simp] theorem jet_one (H t : ℝ) (f : ℝ → ℝ) :
    jet H t f 1 = H * deriv f t := by
  simp [jet]

theorem jet_succ (H t : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    jet H t f (k+1) = H * jet H t (deriv f) k / ((k:ℝ)+1) := by
  simp only [jet, iteratedDeriv_succ', pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring

theorem jet_succ_succ (H t : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    jet H t f (k+2) = H^2 * jet H t (deriv (deriv f)) k / (((k:ℝ)+1)*(k+2)) := by
  rw [jet_succ H t f (k+1), jet_succ, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem jet_const (H t a : ℝ) (k : ℕ) :
    jet H t (fun _ => a) k = if k = 0 then a else 0 := by
  cases k <;> simp [jet, iteratedDeriv_const]

theorem jet_const_mul (H t a : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    jet H t (fun s => a * f s) k = a * jet H t f k := by
  rw [jet, iteratedDeriv_const_mul_field, jet]
  ring

variable {f g x y u v w z : ℝ → ℝ}

theorem jet_add (H t : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    jet H t (fun s => f s + g s) k = jet H t f k + jet H t g k := by
  have hn : (k : ℕ∞ω) ≤ ∞ := by simp
  rw [jet, iteratedDeriv_fun_add (hf.contDiffAt.of_le hn) (hg.contDiffAt.of_le hn),
    jet, jet, mul_add, add_div]

/-- The factorial normalization cancels the binomial in Leibniz's rule. -/
theorem jet_mul (H t : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    jet H t (fun s => f s * g s) k = conv (jet H t f) (jet H t g) k := by
  have hn : (k : ℕ∞ω) ≤ ∞ := by simp
  rw [jet, iteratedDeriv_fun_mul (hf.contDiffAt.of_le hn) (hg.contDiffAt.of_le hn),
    Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, conv]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
  have hfact : (k.choose i : ℝ) * i.factorial * (k-i).factorial = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hpow : H^k = H^i * H^(k-i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [hpow, jet, jet]
  have ha : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hb : ((k-i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp
  rw [← hfact]
  ring

/-- Compute a first derivative from any globally specified differential equation. -/
theorem jet_deriv_eq (H t : ℝ) (he : ∀ s, HasDerivAt f (g s) s) (k : ℕ) :
    jet H t (deriv f) k = jet H t g k := by
  rw [show deriv f = g from funext fun s => (he s).deriv]

/-- Positions and the stiffness are evaluated at the same reference time. -/
theorem jet_stiffness (H t β : ℝ) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    jet H t (fun s => x s * x s + y s * y s + β) =
      stiffJet β (jet H t x) (jet H t y) := by
  funext k
  rw [jet_add H t ((hx.mul hx).add (hy.mul hy)) contDiff_const,
    jet_add H t (hx.mul hx) (hy.mul hy), jet_mul H t hx hx, jet_mul H t hy hy,
    jet_const, stiffJet]

theorem jet_stiffness_variation (H t : ℝ) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    jet H t (fun s => 2 * (x s * u s + y s * v s)) =
      varJet (jet H t x) (jet H t y) (jet H t u) (jet H t v) := by
  funext k
  rw [jet_const_mul, jet_add H t (hx.mul hu) (hy.mul hv), jet_mul H t hx hu,
    jet_mul H t hy hv, varJet]

/-- Both the original oscillators and all passive positions use this acceleration. -/
theorem jet_base_acceleration (H t β h : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (he : ∀ s, HasDerivAt (deriv z) (-(h*h) * ((x s*x s + y s*y s + β) * z s)) s)
    (k : ℕ) :
    jet H t (deriv (deriv z)) k =
      -(h*h) * conv (stiffJet β (jet H t x) (jet H t y)) (jet H t z) k := by
  rw [jet_deriv_eq H t he, jet_const_mul,
    jet_mul H t (((hx.mul hx).add (hy.mul hy)).add contDiff_const) hz,
    jet_stiffness H t β hx hy]

/-- The first variation has the extra term `δc · w`, with `w` the varied base position. -/
theorem jet_variation_acceleration (H t β h : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z)
    (he : ∀ s, HasDerivAt (deriv z)
      (-(h*h) * ((x s*x s + y s*y s + β) * z s + 2*(x s*u s + y s*v s) * w s)) s)
    (k : ℕ) :
    jet H t (deriv (deriv z)) k =
      -(h*h) * (conv (stiffJet β (jet H t x) (jet H t y)) (jet H t z) k +
        conv (varJet (jet H t x) (jet H t y) (jet H t u) (jet H t v)) (jet H t w) k) := by
  have hc := ((hx.mul hx).add (hy.mul hy)).add (contDiff_const (c := β))
  have hd := (contDiff_const (c := (2:ℝ))).mul ((hx.mul hu).add (hy.mul hv))
  rw [jet_deriv_eq H t he, jet_const_mul,
    jet_add H t (hc.mul hz) (hd.mul hw), jet_mul H t hc hz, jet_mul H t hd hw,
    jet_stiffness H t β hx hy, jet_stiffness_variation H t hx hy hu hv]

/-- The exact integrand `c · w²` uses the same stiffness series and a square
computed before the final convolution. -/
theorem jet_integrand (H t β : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hw : ContDiff ℝ ∞ w) (k : ℕ) :
    jet H t (fun s => (x s*x s + y s*y s + β) * (w s*w s)) k =
      conv (stiffJet β (jet H t x) (jet H t y)) (conv (jet H t w) (jet H t w)) k := by
  rw [jet_mul H t (((hx.mul hx).add (hy.mul hy)).add contDiff_const) (hw.mul hw),
    jet_stiffness H t β hx hy, funext (jet_mul H t hw hw)]

/-- Two integrations of the base equation. The same recurrence applies
to a homogeneous passive column, with its own initial data. -/
theorem jet_base_step (H t β h : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (he : ∀ s, HasDerivAt (deriv z) (-(h*h) * ((x s*x s + y s*y s + β) * z s)) s)
    (k : ℕ) :
    jet H t z (k+2) =
      H^2 * (-(h*h) * conv (stiffJet β (jet H t x) (jet H t y)) (jet H t z) k) /
        (((k:ℝ)+1)*(k+2)) := by
  rw [jet_succ_succ, jet_base_acceleration H t β h hx hy hz he]

/-- Two integrations of the variational equation. -/
theorem jet_variation_step (H t β h : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z)
    (he : ∀ s, HasDerivAt (deriv z)
      (-(h*h) * ((x s*x s + y s*y s + β) * z s + 2*(x s*u s + y s*v s) * w s)) s)
    (k : ℕ) :
    jet H t z (k+2) =
      H^2 * (-(h*h) * (conv (stiffJet β (jet H t x) (jet H t y)) (jet H t z) k +
        conv (varJet (jet H t x) (jet H t y) (jet H t u) (jet H t v)) (jet H t w) k)) /
        (((k:ℝ)+1)*(k+2)) := by
  rw [jet_succ_succ, jet_variation_acceleration H t β h hx hy hu hv hw hz he]

/-- A primitive of `c · w²` advances by integrating the coefficients once.
The value of the primitive at the start is unrestricted. -/
theorem jet_integral_step (H t β : ℝ)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hw : ContDiff ℝ ∞ w)
    (he : ∀ s, HasDerivAt f ((x s*x s + y s*y s + β) * (w s*w s)) s)
    (k : ℕ) :
    jet H t f (k+1) =
      H * conv (stiffJet β (jet H t x) (jet H t y)) (conv (jet H t w) (jet H t w)) k /
        ((k:ℝ)+1) := by
  rw [jet_succ, jet_deriv_eq H t he, jet_integrand H t β hx hy hw]

end Kirchhoff.Certificate
