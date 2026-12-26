module

public import Kirchhoff.Cascade.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Passive propagation outside a frequency band

On each short arc the coefficient and its first two derivatives have common bounds.
The arcs need not match at their endpoints. The high-frequency action below absorbs
the oscillatory part of the derivative on each open arc. The change of action at a
join is measured on the same passive vector in the two different time units.
-/

noncomputable section

namespace Kirchhoff.Cascade.Far

set_option linter.concreteInstances false

open Real Set Finset

/-- Squared length in the original position and velocity coordinates. -/
def sizeSq (x v : ℝ) := x ^ 2 + v ^ 2

def action (c x v : ℝ) := √c * x ^ 2 + v ^ 2 / √c

def cross (ρ c d : ℝ) := d / (2 * ρ * c * √c)

def corrected (ρ c d x v : ℝ) := action c x v + cross ρ c d * (x * v)

def crossRate (ρ c d e : ℝ) :=
  e / (2 * ρ * c * √c) - 3 * d ^ 2 / (4 * ρ * c ^ 2 * √c)

/-- Coefficient bounds are independent of the passive label, step and truncation. -/
structure Bounds (M c d e : ℝ) : Prop where
  one : 1 ≤ M
  pos : 0 < c
  upper : c ≤ M
  inverse : c⁻¹ ≤ M
  first : |d| ≤ M
  second : |e| ≤ M

variable {M c d e ρ : ℝ}

lemma Bounds.of_interval {c₀ C D E : ℝ}
    (h₀ : 0 < c₀) (hc : c₀ ≤ c) (hu : c ≤ C) (hd : |d| ≤ D) (he : |e| ≤ E) :
    Bounds (max 1 (max C (max c₀⁻¹ (max D E)))) c d e := by
  have hp := h₀.trans_le hc
  exact ⟨le_max_left .., hp, le_max_of_le_right (le_max_of_le_left hu),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      ((inv_le_inv₀ hp h₀).mpr hc))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hd))),
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right he)))⟩

lemma Bounds.Mpos (h : Bounds M c d e) : 0 < M := zero_lt_one.trans_le h.one

lemma Bounds.sqrt_upper (h : Bounds M c d e) : √c ≤ M :=
  Real.sqrt_le_iff.mpr ⟨h.Mpos.le, h.upper.trans (by nlinarith [h.one])⟩

lemma Bounds.sqrt_inverse (h : Bounds M c d e) : (√c)⁻¹ ≤ M := by
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_iff.mpr ⟨h.Mpos.le, h.inverse.trans (by nlinarith [h.one])⟩

lemma sizeSq_nonneg (x v : ℝ) : 0 ≤ sizeSq x v := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma abs_mul_le_sizeSq (x v : ℝ) : |x * v| ≤ sizeSq x v := by
  unfold sizeSq
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x+v), sq_nonneg (x-v)]

section Differentiation

variable {X V C D : ℝ → ℝ} {t : ℝ}

lemma hasDerivAt_sizeSq
    (hx : HasDerivAt X (ρ * V t) t) (hv : HasDerivAt V (-ρ * c * X t) t) :
    HasDerivAt (fun s => sizeSq (X s) (V s)) (2 * ρ * (1-c) * (X t * V t)) t := by
  apply ((hx.fun_pow 2).add (hv.fun_pow 2)).congr_deriv
  ring

lemma hasDerivAt_action (hρ : 0 < ρ) (hp : 0 < C t)
    (hc : HasDerivAt C d t)
    (hx : HasDerivAt X (ρ * V t) t) (hv : HasDerivAt V (-ρ * C t * X t) t) :
    HasDerivAt (fun s => action (C s) (X s) (V s))
      (-cross ρ (C t) d * (ρ * V t * V t + X t * (-ρ * C t * X t))) t := by
  have hr := hc.sqrt hp.ne'
  have hs : 0 < √(C t) := Real.sqrt_pos.mpr hp
  apply ((hr.fun_mul (hx.fun_pow 2)).add ((hv.fun_pow 2).fun_div hr hs.ne')).congr_deriv
  simp only [cross, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hr2 := Real.sq_sqrt hp.le
  generalize √(C t) = r at *
  rw [← hr2]
  field_simp
  ring

lemma hasDerivAt_cross (hρ : 0 < ρ) (hp : 0 < C t)
    (hc : HasDerivAt C (D t) t) (hd : HasDerivAt D e t) :
    HasDerivAt (fun s => cross ρ (C s) (D s)) (crossRate ρ (C t) (D t) e) t := by
  have hr := hc.sqrt hp.ne'
  have hs : 0 < √(C t) := Real.sqrt_pos.mpr hp
  apply (hd.fun_div ((hc.const_mul (2*ρ)).fun_mul hr) (by dsimp; positivity)).congr_deriv
  simp only [crossRate]
  have hr2 := Real.sq_sqrt hp.le
  generalize √(C t) = r at *
  rw [← hr2]
  field_simp
  ring

/-- Cancellation of the entire derivative of the uncorrected action. -/
lemma hasDerivAt_corrected (hρ : 0 < ρ) (hp : 0 < C t)
    (hc : HasDerivAt C (D t) t) (hd : HasDerivAt D e t)
    (hx : HasDerivAt X (ρ * V t) t) (hv : HasDerivAt V (-ρ * C t * X t) t) :
    HasDerivAt (fun s => corrected ρ (C s) (D s) (X s) (V s))
      (crossRate ρ (C t) (D t) e * (X t * V t)) t := by
  apply ((hasDerivAt_action hρ hp hc hx hv).add
    ((hasDerivAt_cross hρ hp hc hd).fun_mul (hx.fun_mul hv))).congr_deriv
  ring

end Differentiation

section Estimates

lemma Bounds.action_le (h : Bounds M c d e) (x v : ℝ) :
    action c x v ≤ M * sizeSq x v := by
  unfold action sizeSq
  rw [mul_add, div_eq_inv_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h.sqrt_upper (sq_nonneg x))
    (mul_le_mul_of_nonneg_right h.sqrt_inverse (sq_nonneg v))

lemma Bounds.le_action (h : Bounds M c d e) (x v : ℝ) :
    sizeSq x v ≤ M * action c x v := by
  have hr := Real.sqrt_pos.mpr h.pos
  have h₁ : 1 ≤ M * √c := by
    simpa [hr.ne'] using mul_le_mul_of_nonneg_right h.sqrt_inverse hr.le
  have h₂ : 1 ≤ M * (√c)⁻¹ := by
    simpa [hr.ne'] using mul_le_mul_of_nonneg_right h.sqrt_upper (inv_pos.mpr hr).le
  unfold action sizeSq
  rw [mul_add, div_eq_inv_mul, ← mul_assoc, ← mul_assoc]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) h₁)
    (le_mul_of_one_le_left (sq_nonneg _) h₂)

lemma Bounds.abs_cross (h : Bounds M c d e) (hρ : 0 < ρ) :
    |cross ρ c d| ≤ M ^ 3 * ρ⁻¹ := by
  have hc := h.pos
  have hm := h.Mpos
  calc
    _ = (1/2:ℝ) * |d| * ρ⁻¹ * c⁻¹ * (√c)⁻¹ := by
      rw [cross, abs_div, abs_of_pos (show 0 < 2 * ρ * c * √c by positivity)]
      field_simp
    _ ≤ (1/2:ℝ) * M * ρ⁻¹ * M * M := by
      gcongr
      · exact h.first
      · exact h.inverse
      · exact h.sqrt_inverse
    _ = 1/2 * (M ^ 3 * ρ⁻¹) := by ring
    _ ≤ M ^ 3 * ρ⁻¹ := mul_le_of_le_one_left (by positivity) (by norm_num)

lemma Bounds.abs_crossRate (h : Bounds M c d e) (hρ : 0 < ρ) :
    |crossRate ρ c d e| ≤ 2 * M ^ 5 * ρ⁻¹ := by
  have hc := h.pos
  have hm := h.Mpos
  have he : |e / (2 * ρ * c * √c)| ≤ M ^ 3 * ρ⁻¹ :=
    (show Bounds M c e d from ⟨h.one,h.pos,h.upper,h.inverse,h.second,h.first⟩).abs_cross hρ
  calc
    _ ≤ |e / (2 * ρ * c * √c)| + |3 * d ^ 2 / (4 * ρ * c ^ 2 * √c)| :=
      abs_sub _ _
    _ ≤ M ^ 3 * ρ⁻¹ + M ^ 5 * ρ⁻¹ := by
      apply add_le_add he
      calc
        _ = (3/4:ℝ) * |d| ^ 2 * ρ⁻¹ * (c⁻¹)^2 * (√c)⁻¹ := by
          rw [abs_of_nonneg (by positivity), sq_abs]
          field_simp
        _ ≤ (3/4:ℝ) * M ^ 2 * ρ⁻¹ * M^2 * M := by
          gcongr
          · exact h.first
          · exact h.inverse
          · exact h.sqrt_inverse
        _ = 3/4 * (M ^ 5 * ρ⁻¹) := by ring
        _ ≤ M ^ 5 * ρ⁻¹ := mul_le_of_le_one_left (by positivity) (by norm_num)
    _ ≤ 2 * M ^ 5 * ρ⁻¹ := by
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (show 3 ≤ 5 by decide))
        (inv_pos.mpr hρ).le]

lemma Bounds.cross_small (h : Bounds M c d e) (hh : 2 * M ^ 4 ≤ ρ) :
    M * |cross ρ c d| ≤ 1 / 2 := by
  have hm := h.Mpos
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hh
  calc
    _ ≤ M * (M ^ 3 * ρ⁻¹) := mul_le_mul_of_nonneg_left (h.abs_cross hρ) hm.le
    _ = M ^ 4 * ρ⁻¹ := by ring
    _ ≤ 1 / 2 := (mul_inv_le_iff₀ hρ).mpr (by linarith)

lemma Bounds.le_corrected (h : Bounds M c d e) (hh : 2 * M ^ 4 ≤ ρ) (x v : ℝ) :
    sizeSq x v ≤ 2 * M * corrected ρ c d x v := by
  have h₁ : |M * (cross ρ c d * (x * v))| ≤ 1/2 * sizeSq x v := by
    rw [abs_mul, abs_of_pos h.Mpos, abs_mul, ← mul_assoc]
    exact mul_le_mul (h.cross_small hh) (abs_mul_le_sizeSq x v) (abs_nonneg _) (by norm_num)
  unfold corrected
  linarith only [h.le_action x v, (abs_le.mp h₁).1]

lemma Bounds.corrected_nonneg (h : Bounds M c d e) (hh : 2 * M ^ 4 ≤ ρ) (x v : ℝ) :
    0 ≤ corrected ρ c d x v :=
  nonneg_of_mul_nonneg_right ((sizeSq_nonneg x v).trans (h.le_corrected hh x v))
    (mul_pos two_pos h.Mpos)

lemma Bounds.corrected_le (h : Bounds M c d e) (hh : 2 * M ^ 4 ≤ ρ) (x v : ℝ) :
    corrected ρ c d x v ≤ 2 * M * sizeSq x v := by
  have hcross : |cross ρ c d| ≤ M :=
    (le_mul_of_one_le_left (abs_nonneg _) h.one).trans
      ((h.cross_small hh).trans (by linarith [h.one]))
  have hc : |cross ρ c d * (x * v)| ≤ M * sizeSq x v := by
    rw [abs_mul]
    exact mul_le_mul hcross (abs_mul_le_sizeSq x v) (abs_nonneg _) h.Mpos.le
  unfold corrected
  linarith only [h.action_le x v, (abs_le.mp hc).2]

/-- Scalar differential inequality for the corrected action. -/
lemma Bounds.corrected_rate (h : Bounds M c d e) (hh : 2 * M ^ 4 ≤ ρ) (x v : ℝ) :
    |crossRate ρ c d e * (x * v)| ≤
      4 * M ^ 6 * ρ⁻¹ * corrected ρ c d x v := by
  have hm := h.Mpos
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hh
  rw [abs_mul]
  calc
    _ ≤ 2 * M ^ 5 * ρ⁻¹ * (2 * M * corrected ρ c d x v) :=
      mul_le_mul (h.abs_crossRate hρ) ((abs_mul_le_sizeSq x v).trans (h.le_corrected hh x v))
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

end Estimates

/-- A two-sided relative bound that is meaningful also on the zero vector. -/
structure Distortion (r p q : ℝ) : Prop where
  forward : q ≤ Real.exp r * p
  backward : p ≤ Real.exp r * q

namespace Distortion

variable {p q s r r' : ℝ}

lemma refl (p : ℝ) : Distortion 0 p p := by constructor <;> simp

lemma symm (h : Distortion r p q) : Distortion r q p := ⟨h.backward, h.forward⟩

lemma mono (h : Distortion r p q) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : r ≤ r') :
    Distortion r' p q :=
  ⟨h.forward.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) hp),
    h.backward.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) hq)⟩

lemma trans (h : Distortion r p q) (h' : Distortion r' q s) : Distortion (r + r') p s := by
  constructor
  · calc
      _ ≤ Real.exp r' * (Real.exp r * p) :=
        h'.forward.trans (mul_le_mul_of_nonneg_left h.forward (Real.exp_pos _).le)
      _ = _ := by rw [Real.exp_add]; ring
  · calc
      _ ≤ Real.exp r * (Real.exp r' * s) :=
        h.backward.trans (mul_le_mul_of_nonneg_left h'.backward (Real.exp_pos _).le)
      _ = _ := by rw [Real.exp_add]; ring

/-- Gronwall in both time directions, with no division by the measured quantity. -/
lemma of_deriv {Y Z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt Y (Z t) t)
    (hb : ∀ t ∈ Icc a b, |Z t| ≤ r * Y t) :
    Distortion (r * (b - a)) (Y a) (Y b) := by
  have aux (k t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun u => Real.exp (k * u) * Y u)
        (Real.exp (k*t) * (k * Y t + Z t)) t := by
    apply (((hasDerivAt_id' t).const_mul k).exp.fun_mul (hd t ht)).congr_deriv
    ring
  have h1 : AntitoneOn (fun t => Real.exp (-r * t) * Y t) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (aux (-r) t ht).continuousAt.continuousWithinAt)
      (fun t ht => (aux (-r) t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith only [(abs_le.mp (hb t (interior_subset ht))).2])
  have h2 : MonotoneOn (fun t => Real.exp (r * t) * Y t) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (aux r t ht).continuousAt.continuousWithinAt)
      (fun t ht => (aux r t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le
      (by linarith only [(abs_le.mp (hb t (interior_subset ht))).1])
  constructor
  · apply (mul_le_mul_iff_right₀ (Real.exp_pos (-r*b))).mp
    rw [← mul_assoc, ← Real.exp_add, show -r*b+r*(b-a) = -r*a by ring]
    exact h1 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  · apply (mul_le_mul_iff_right₀ (Real.exp_pos (r*a))).mp
    rw [← mul_assoc, ← Real.exp_add, show r*a+r*(b-a) = r*b by ring]
    exact h2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma chain {f g u w : ℕ → ℝ} {n : ℕ}
    (ha : ∀ i ≤ n, Distortion (u i) (f i) (g i))
    (hj : ∀ i < n, Distortion (w i) (g i) (f (i+1))) :
    Distortion ((∑ i ∈ range (n+1), u i) + ∑ i ∈ range n, w i) (f 0) (g n) := by
  induction n with
  | zero => simpa using ha 0 le_rfl
  | succ n ih =>
    have h := ((ih (fun i hi => ha i (Nat.le_succ_of_le hi))
      (fun i hi => hj i (Nat.lt_succ_of_lt hi))).trans (hj n (Nat.lt_succ_self n))).trans
      (ha (n+1) le_rfl)
    rw [sum_range_succ u, sum_range_succ w]
    convert h using 1
    ring

end Distortion

section Jump

variable {b f g σ : ℝ}

lemma Bounds.sqrt_jump (h : Bounds M c d e) (k : Bounds M b f g) :
    |√b - √c| ≤ M * |b-c| := by
  have hc := Real.sqrt_pos.mpr h.pos
  have hb := Real.sqrt_pos.mpr k.pos
  have hi : (√b + √c)⁻¹ ≤ M :=
    ((inv_le_inv₀ (by positivity) hc).mpr (le_add_of_nonneg_left hb.le)).trans
      h.sqrt_inverse
  calc
    _ = |(√b + √c)⁻¹ * (b-c)| := by
      congr 1
      rw [← div_eq_inv_mul, eq_div_iff (by positivity : √b + √c ≠ 0)]
      nlinarith [Real.sq_sqrt h.pos.le, Real.sq_sqrt k.pos.le]
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (√b + √c)⁻¹)]
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

lemma Bounds.action_jump (h : Bounds M c d e) (k : Bounds M b f g) (x v : ℝ) :
    |action b x v - action c x v| ≤ M ^ 3 * |b-c| * sizeSq x v := by
  have hc := Real.sqrt_pos.mpr h.pos
  have hb := Real.sqrt_pos.mpr k.pos
  have hm := h.Mpos
  have hi : |(√b)⁻¹ - (√c)⁻¹| ≤ M ^ 3 * |b-c| := by
    calc
      _ = |(√c - √b) * (√b)⁻¹ * (√c)⁻¹| := by congr 1; field_simp
      _ ≤ M * |b-c| * M * M := by
        rw [abs_mul, abs_mul, abs_sub_comm (√c), abs_of_pos (inv_pos.mpr hb),
          abs_of_pos (inv_pos.mpr hc)]
        exact mul_le_mul
          (mul_le_mul (h.sqrt_jump k) k.sqrt_inverse (inv_pos.mpr hb).le (by positivity))
          h.sqrt_inverse (inv_pos.mpr hc).le (by positivity)
      _ = _ := by ring
  have hs : |√b - √c| ≤ M ^ 3 * |b-c| :=
    (h.sqrt_jump k).trans (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ h.one (show 1 ≤ 3 by decide)) (abs_nonneg _))
  calc
    _ = |(√b - √c) * x ^ 2 + ((√b)⁻¹ - (√c)⁻¹) * v ^ 2| := by
      unfold action
      simp only [div_eq_inv_mul]
      congr 1
      ring
    _ ≤ |(√b - √c) * x ^ 2| + |((√b)⁻¹ - (√c)⁻¹) * v ^ 2| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg v),
        sizeSq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg x))
        (mul_le_mul_of_nonneg_right hi (sq_nonneg v))

/-- A jump need not preserve either the derivative of the coefficient or the frequency
in generation units. Only the propagated pair is unchanged. -/
lemma Bounds.jump_cost (h : Bounds M c d e) (k : Bounds M b f g)
    (hρ : 2 * M ^ 4 ≤ ρ) (hσ : 2 * M ^ 4 ≤ σ) (x v : ℝ) :
    corrected σ b f x v ≤ Real.exp (2 * M ^ 4 * (|b-c| + ρ⁻¹ + σ⁻¹)) *
      corrected ρ c d x v := by
  have hm := h.Mpos
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hq : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have h₁ : |cross ρ c d * (x*v)| ≤ M^3 * ρ⁻¹ * sizeSq x v := by
    rw [abs_mul]
    exact mul_le_mul (h.abs_cross hp) (abs_mul_le_sizeSq x v) (abs_nonneg _) (by positivity)
  have h₂ : |cross σ b f * (x*v)| ≤ M^3 * σ⁻¹ * sizeSq x v := by
    rw [abs_mul]
    exact mul_le_mul (k.abs_cross hq) (abs_mul_le_sizeSq x v) (abs_nonneg _) (by positivity)
  calc
    _ ≤ corrected ρ c d x v + M ^ 3 * (|b-c| + ρ⁻¹ + σ⁻¹) * sizeSq x v := by
      unfold corrected
      linarith only [(abs_le.mp (h.action_jump k x v)).2, (abs_le.mp h₁).1, (abs_le.mp h₂).2]
    _ ≤ corrected ρ c d x v + M ^ 3 * (|b-c| + ρ⁻¹ + σ⁻¹) *
        (2 * M * corrected ρ c d x v) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.le_corrected hρ x v) (by positivity))
    _ = (2 * M ^ 4 * (|b-c| + ρ⁻¹ + σ⁻¹) + 1) * corrected ρ c d x v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (h.corrected_nonneg hρ x v)

lemma Bounds.jump (h : Bounds M c d e) (k : Bounds M b f g)
    (hρ : 2 * M ^ 4 ≤ ρ) (hσ : 2 * M ^ 4 ≤ σ) (x v : ℝ) :
    Distortion (2 * M ^ 4 * (|b-c| + ρ⁻¹ + σ⁻¹))
      (corrected ρ c d x v) (corrected σ b f x v) := by
  refine ⟨h.jump_cost k hρ hσ x v, ?_⟩
  rw [abs_sub_comm b c, add_right_comm |c-b|]
  exact k.jump_cost h hσ hρ x v

end Jump

/-- One passive arc in generation time. Frequency is constant on an arc. -/
structure Motion where
  ρ : ℝ
  T : ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  x : ℝ → ℝ
  v : ℝ → ℝ

namespace Motion

def S (u : Motion) (t : ℝ) := sizeSq (u.x t) (u.v t)
def H (u : Motion) (t : ℝ) := corrected u.ρ (u.c t) (u.d t) (u.x t) (u.v t)
def lengthAt (u : Motion) (t : ℝ) := √(u.S t)

structure Controlled (M : ℝ) (u : Motion) : Prop where
  freq_pos : 0 < u.ρ
  duration : 0 ≤ u.T
  bound : ∀ t ∈ Icc 0 u.T, Bounds M (u.c t) (u.d t) (u.e t)
  coeff : ∀ t ∈ Icc 0 u.T, HasDerivAt u.c (u.d t) t
  coeff' : ∀ t ∈ Icc 0 u.T, HasDerivAt u.d (u.e t) t
  dx : ∀ t ∈ Icc 0 u.T, HasDerivAt u.x (u.ρ * u.v t) t
  dv : ∀ t ∈ Icc 0 u.T, HasDerivAt u.v (-u.ρ * u.c t * u.x t) t

/-- At a join the two time coordinates can have different scales. -/
def Joined (u w : Motion) := u.x u.T = w.x 0 ∧ u.v u.T = w.v 0

def jumpSize (u w : Motion) : ℝ := |w.c 0 - u.c u.T|

variable {u w : Motion} {a b : ℝ}

lemma S_nonneg (u : Motion) (t : ℝ) : 0 ≤ u.S t := sizeSq_nonneg ..

lemma Controlled.start (h : Controlled M u) : Bounds M (u.c 0) (u.d 0) (u.e 0) :=
  h.bound 0 (left_mem_Icc.mpr h.duration)

lemma Controlled.finish (h : Controlled M u) : Bounds M (u.c u.T) (u.d u.T) (u.e u.T) :=
  h.bound u.T (right_mem_Icc.mpr h.duration)

lemma Controlled.high (h : Controlled M u) (hh : 2 * M ^ 4 ≤ u.ρ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u.T) :
    Distortion (4 * M ^ 6 * u.ρ⁻¹ * (b-a)) (u.H a) (u.H b) := by
  have sub : Icc a b ⊆ Icc 0 u.T := Icc_subset_Icc ha hb
  exact Distortion.of_deriv (Y := u.H)
    (Z := fun t => crossRate u.ρ (u.c t) (u.d t) (u.e t) * (u.x t * u.v t)) hab
    (fun t ht => hasDerivAt_corrected h.freq_pos (h.bound t (sub ht)).pos
      (h.coeff t (sub ht)) (h.coeff' t (sub ht)) (h.dx t (sub ht)) (h.dv t (sub ht)))
    (fun t ht => (h.bound t (sub ht)).corrected_rate hh (u.x t) (u.v t))

lemma Controlled.high_join (h : Controlled M u) (k : Controlled M w)
    (hu : 2 * M ^ 4 ≤ u.ρ) (hw : 2 * M ^ 4 ≤ w.ρ) (hj : u.Joined w) :
    Distortion (2 * M ^ 4 * (u.jumpSize w + u.ρ⁻¹ + w.ρ⁻¹)) (u.H u.T) (w.H 0) := by
  unfold H
  rw [hj.1, hj.2]
  exact h.finish.jump k.start hu hw (w.x 0) (w.v 0)

lemma Controlled.low (h : Controlled M u) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u.T) :
    Distortion (2 * M * u.ρ * (b-a)) (u.S a) (u.S b) := by
  have sub : Icc a b ⊆ Icc 0 u.T := Icc_subset_Icc ha hb
  refine Distortion.of_deriv (Y := u.S)
    (Z := fun t => 2 * u.ρ * (1-u.c t) * (u.x t*u.v t)) hab
    (fun t ht => hasDerivAt_sizeSq (h.dx t (sub ht)) (h.dv t (sub ht))) ?_
  intro t ht
  have hc := h.bound t (sub ht)
  have hρ := h.freq_pos
  have hm := hc.Mpos
  have h1 : |1-u.c t| ≤ M := by
    rw [abs_le]
    constructor <;> linarith [hc.pos, hc.upper, hc.one]
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < 2*u.ρ by positivity), mul_right_comm 2 M u.ρ]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (abs_mul_le_sizeSq _ _)
    (abs_nonneg _) (by positivity)

/-- A differential bound for squared length gives half that exponent for length. -/
lemma sqrt_transfer {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : q ≤ Real.exp r * p) : √q ≤ Real.exp (r/2) * √p := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt hq,
    mul_pow, Real.sq_sqrt hp, pow_two, ← Real.exp_add, add_halves]
  exact h

lemma Controlled.low_length (h : Controlled M u) {t : ℝ} (ht : t ∈ Icc 0 u.T) :
    u.lengthAt t ≤ Real.exp (M * u.ρ * u.T) * u.lengthAt 0 := by
  have ha := h.low le_rfl ht.1 ht.2
  have hx := sqrt_transfer (u.S_nonneg 0) (u.S_nonneg t) ha.forward
  have hm := h.start.Mpos
  have hp := h.freq_pos
  apply hx.trans
  unfold lengthAt
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ M*u.ρ by positivity)]

private lemma dot_bound (p q x v : ℝ) :
    |p*x + q*v| ≤ √(sizeSq p q) * √(sizeSq x v) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), sq_abs,
    mul_pow, Real.sq_sqrt (sizeSq_nonneg ..), Real.sq_sqrt (sizeSq_nonneg ..)]
  unfold sizeSq
  nlinarith only [sq_nonneg (p*v-q*x)]

lemma Controlled.speed_le (h : Controlled M u) {t : ℝ} (ht : t ∈ Icc 0 u.T) :
    √(sizeSq (u.ρ * u.v t) (-u.ρ * u.c t * u.x t)) ≤ M * u.ρ * u.lengthAt t := by
  have hc := h.bound t ht
  have hm := hc.Mpos
  have hp := h.freq_pos
  unfold lengthAt
  rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (sizeSq_nonneg ..),
    mul_pow, Real.sq_sqrt (u.S_nonneg _)]
  unfold S sizeSq
  have hc' := (sq_le_sq₀ hc.pos.le hm.le).mpr hc.upper
  have hm' : 1 ≤ M^2 := by nlinarith [hc.one]
  nlinarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ u.ρ^2 * (u.x t)^2 by positivity),
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ u.ρ^2 * (u.v t)^2 by positivity)]

private lemma Controlled.dot_step (h : Controlled M u) (p q : ℝ) :
    |p * u.x u.T + q * u.v u.T - (p * u.x 0 + q * u.v 0)| ≤
      √(sizeSq p q) * (M * u.ρ * (Real.exp (M*u.ρ*u.T) * u.lengthAt 0)) * u.T := by
  let F := fun t => p * u.x t + q * u.v t
  let D := fun t => p * (u.ρ * u.v t) + q * (-u.ρ * u.c t * u.x t)
  have hd : ∀ t ∈ Icc 0 u.T, HasDerivWithinAt F (D t) (Icc 0 u.T) t := by
    intro t ht
    exact (((h.dx t ht).const_mul p).add ((h.dv t ht).const_mul q)).hasDerivWithinAt
  have hb : ∀ t ∈ Ico 0 u.T, ‖D t‖ ≤
      √(sizeSq p q) * (M * u.ρ * (Real.exp (M*u.ρ*u.T) * u.lengthAt 0)) := by
    intro t ht
    have hs : t ∈ Icc 0 u.T := ⟨ht.1,ht.2.le⟩
    rw [Real.norm_eq_abs]
    exact (dot_bound p q _ _).trans (mul_le_mul_of_nonneg_left
      ((h.speed_le hs).trans (mul_le_mul_of_nonneg_left (h.low_length hs)
        (mul_pos h.start.Mpos h.freq_pos).le)) (Real.sqrt_nonneg _))
  simpa only [F, Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb u.T (right_mem_Icc.mpr h.duration)

/-- The slow-difference constant for passive labels can be chosen before the trial
is solved. The frequency cap is only needed here, not in the low-frequency
propagation estimate. -/
theorem Controlled.slow_step (h : Controlled M u) {D L : ℝ}
    (hT : u.T ≤ D) (hL : u.ρ ≤ L) :
    √(sizeSq (u.x u.T - u.x 0) (u.v u.T - u.v 0)) ≤
      D * M * Real.exp (D*M*L) * u.ρ * u.lengthAt 0 := by
  set p := u.x u.T - u.x 0
  set q := u.v u.T - u.v 0
  have h0 := h.duration
  have hD := h0.trans hT
  have hm := h.start.Mpos
  have hp := h.freq_pos
  have hL' := hp.trans_le hL
  have hn : 0 ≤ u.lengthAt 0 := Real.sqrt_nonneg _
  rcases (Real.sqrt_nonneg (sizeSq p q)).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  apply (mul_le_mul_iff_right₀ hz).mp
  calc
    _ = sizeSq p q := Real.mul_self_sqrt (sizeSq_nonneg p q)
    _ = p * u.x u.T + q * u.v u.T - (p * u.x 0 + q * u.v 0) := by
      unfold sizeSq
      dsimp [p, q]
      ring
    _ ≤ _ := by
      apply (le_abs_self _).trans
      apply (h.dot_step p q).trans
      rw [show D * M * Real.exp (D*M*L) * u.ρ * u.lengthAt 0 =
        M*u.ρ*(Real.exp (M*L*D)*u.lengthAt 0)*D by rw [show D*M*L = M*L*D by ring]; ring,
        mul_assoc (√(sizeSq p q)) _ u.T]
      gcongr

/-- A chain may start or end at a cut or in the interior of a generation. -/
structure Chain (M : ℝ) (U : ℕ → Motion) (n : ℕ) : Prop where
  controlled : ∀ i ≤ n, Controlled M (U i)
  join : ∀ i < n, Joined (U i) (U (i+1))

variable {U : ℕ → Motion} {n : ℕ}

def highCost (M : ℝ) (U : ℕ → Motion) (n : ℕ) :=
  (∑ i ∈ range (n+1), 4 * M ^ 6 * (U i).ρ⁻¹ * (U i).T) +
    ∑ i ∈ range n,
      2 * M ^ 4 * ((U i).jumpSize (U (i+1)) + (U i).ρ⁻¹ + (U (i+1)).ρ⁻¹)

theorem Chain.high_action (h : Chain M U n) (hh : ∀ i ≤ n, 2 * M ^ 4 ≤ (U i).ρ) :
    Distortion (highCost M U n) ((U 0).H 0) ((U n).H (U n).T) := by
  apply Distortion.chain (f := fun i => (U i).H 0) (g := fun i => (U i).H (U i).T)
  · intro i hi
    have ha := h.controlled i hi
    simpa only [sub_zero] using ha.high (hh i hi) le_rfl ha.duration le_rfl
  · intro i hi
    exact (h.controlled i hi.le).high_join (h.controlled (i+1) hi) (hh i hi.le)
      (hh (i+1) hi) (h.join i hi)

private lemma length_bound {p q s r k : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : q ≤ k * s) (ht : s ≤ Real.exp r * (k * p)) :
    √q ≤ Real.exp (k + r / 2) * √p := by
  have he : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
  rw [Real.exp_add]
  calc
    _ ≤ k * Real.exp (r/2) * √p := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt hq, mul_pow,
        Real.sq_sqrt hp, mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves]
      apply hs.trans
      apply (mul_le_mul_of_nonneg_left ht hk.le).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by gcongr

theorem Chain.high (h : Chain M U n) (hh : ∀ i ≤ n, 2 * M ^ 4 ≤ (U i).ρ) :
    Distortion (2*M + highCost M U n / 2)
      ((U 0).lengthAt 0) ((U n).lengthAt (U n).T) := by
  have hs := (h.controlled 0 (Nat.zero_le _)).start
  have ht := (h.controlled n le_rfl).finish
  have hp := hh 0 (Nat.zero_le _)
  have hq := hh n le_rfl
  have hc := h.high_action hh
  have hk := mul_pos two_pos hs.Mpos
  constructor
  · exact length_bound hk (S_nonneg ..) (S_nonneg ..) (ht.le_corrected hq _ _)
      (hc.forward.trans (mul_le_mul_of_nonneg_left (hs.corrected_le hp _ _) (Real.exp_pos _).le))
  · exact length_bound hk (S_nonneg ..) (S_nonneg ..) (hs.le_corrected hp _ _)
      (hc.backward.trans (mul_le_mul_of_nonneg_left (ht.corrected_le hq _ _) (Real.exp_pos _).le))

theorem Chain.low (h : Chain M U n) :
    Distortion (∑ i ∈ range (n+1), M * (U i).ρ * (U i).T)
      ((U 0).lengthAt 0) ((U n).lengthAt (U n).T) := by
  have ha : ∀ i ≤ n, Distortion (M * (U i).ρ * (U i).T)
      ((U i).lengthAt 0) ((U i).lengthAt (U i).T) := by
    intro i hi
    have h₁ := h.controlled i hi
    have hd := h₁.low le_rfl h₁.duration le_rfl
    have h₂ : 2*M*(U i).ρ*((U i).T-0)/2 = M*(U i).ρ*(U i).T := by ring
    constructor
    · simpa only [h₂, lengthAt] using sqrt_transfer ((U i).S_nonneg _) ((U i).S_nonneg _) hd.forward
    · simpa only [h₂, lengthAt] using sqrt_transfer ((U i).S_nonneg _) ((U i).S_nonneg _) hd.backward
  have hj : ∀ i < n, Distortion 0 ((U i).lengthAt (U i).T) ((U (i+1)).lengthAt 0) := by
    intro i hi
    unfold lengthAt S
    rw [(h.join i hi).1, (h.join i hi).2]
    exact Distortion.refl _
  simpa using Distortion.chain (w := fun _ => 0) ha hj

def totalJump (U : ℕ → Motion) (n : ℕ) :=
  ∑ i ∈ range n, (U i).jumpSize (U (i+1))

def fastFactor (M D : ℝ) := 2*M^6*D + 2*M^4

/-- Each reciprocal frequency contributes to at most two join costs. -/
theorem Chain.high_cost_le (h : Chain M U n) {D : ℝ}
    (ht : ∀ i ≤ n, (U i).T ≤ D) :
    2*M + highCost M U n / 2 ≤
      2*M + fastFactor M D * (∑ i ∈ range (n+1), (U i).ρ⁻¹) + M^4 * totalJump U n := by
  let W := ∑ i ∈ range (n+1), (U i).ρ⁻¹
  have hm := (h.controlled 0 (Nat.zero_le _)).start.Mpos
  have h₁ : (∑ i ∈ range (n+1), 4 * M ^ 6 * (U i).ρ⁻¹ * (U i).T) ≤ 4*M^6*D*W := by
    unfold W
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have hp := (h.controlled i hi').freq_pos
    rw [mul_right_comm (4*M^6) D]
    exact mul_le_mul_of_nonneg_left (ht i hi') (by positivity)
  have h₂ : (∑ i ∈ range n, (U i).ρ⁻¹) ≤ W := by
    unfold W
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (inv_pos.mpr (h.controlled n le_rfl).freq_pos).le
  have h₃ : (∑ i ∈ range n, (U (i+1)).ρ⁻¹) ≤ W := by
    unfold W
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (inv_pos.mpr (h.controlled 0 (Nat.zero_le _)).freq_pos).le
  have h₄ : (∑ i ∈ range n,
      2 * M ^ 4 * ((U i).jumpSize (U (i+1)) + (U i).ρ⁻¹ + (U (i+1)).ρ⁻¹)) ≤
      2*M^4*(totalJump U n + W + W) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h₂) h₃) (by positivity)
  unfold highCost fastFactor
  change _ ≤ 2*M + (2*M^6*D + 2*M^4) * W + M^4 * totalJump U n
  linarith only [h₁, h₄]

end Motion

open Filter

variable {J K l n : ℕ} {a α D W C V κ : ℝ} {U : ℕ → Motion} {j : ℕ → ℕ}

/-- The integer index `j i` is the generation to which step `i` and its outgoing
join are charged. There are `n+1` steps and `n` joins. -/
structure Schedule [Growth] (M D C V κ : ℝ) (J : ℕ) (U : ℕ → Motion) (n : ℕ) (j : ℕ → ℕ) :
    Prop extends Motion.Chain M U n where
  duration : ∀ i ≤ n, (U i).T ≤ D
  count : ∀ m : ℕ, (((range (n+1)).filter (fun i => j i = m)).card : ℝ) ≤ C * H J m
  jumps : ∀ m : ℕ, (∑ i ∈ range n with j i = m, (U i).jumpSize (U (i+1))) ≤
    V * H J m * δ κ J m

/-- Sufficiently far before introduction. The constant `W` bounds reciprocal
frequency in units of the generation scale. -/
def Past (a W : ℝ) (l K : ℕ) (U : ℕ → Motion) (n : ℕ) (j : ℕ → ℕ) :=
  ∀ i ≤ n, j i < l-K ∧ (U i).ρ⁻¹ ≤ W * (a⁻¹)^(l - j i)

/-- Sufficiently far after removal. -/
def Future (a W : ℝ) (l K : ℕ) (U : ℕ → Motion) (n : ℕ) (j : ℕ → ℕ) :=
  ∀ i ≤ n, l+K < j i ∧ (U i).ρ ≤ W * (a⁻¹)^(j i - l)

lemma Schedule.past_sum [Growth] (s : Schedule M D C V κ J U n j) (p : Past a W l K U n j)
    (ha : 1 < a) (hw : 0 < W) :
    (∑ i ∈ range (n+1), (U i).ρ⁻¹) ≤
      C * W * ∑ m ∈ range (l-K), H J m * (a⁻¹)^(l-m) := by
  have hp := zero_lt_one.trans ha
  have hj : ∀ i ∈ range (n+1), j i ∈ range (l-K) := by
    intro i hi
    exact mem_range.mpr (p i (Nat.le_of_lt_succ (mem_range.mp hi))).1
  rw [← Finset.sum_fiberwise_of_maps_to hj, Finset.mul_sum]
  apply sum_le_sum
  intro m _
  calc
    _ ≤ ∑ _i ∈ range (n+1) with j _i = m, W * (a⁻¹)^(l-m) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, hij⟩ := mem_filter.mp hi
      rw [← hij]
      exact (p i (Nat.le_of_lt_succ (mem_range.mp hi))).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (s.count m) (by positivity)).trans_eq (by ring)

lemma Schedule.jump_sum [Growth] (s : Schedule M D C V κ J U n j) (p : Past a W l K U n j)
    (hv : 0 ≤ V) (hδ : ∀ m, H J m * δ κ J m ≤ 1) :
    Motion.totalJump U n ≤ V * l := by
  have hj : ∀ i ∈ range n, j i ∈ range l := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (p i (mem_range.mp hi).le).1 (Nat.sub_le ..))
  unfold Motion.totalJump
  rw [← Finset.sum_fiberwise_of_maps_to hj]
  calc
    _ ≤ ∑ _m ∈ range l, V := by
      apply sum_le_sum
      intro m _
      exact (s.jumps m).trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hv (hδ m))
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma Schedule.future_sum [Growth] (s : Schedule M D C V κ J U n j) (p : Future a W l K U n j)
    (ha : 1 < a) (hw : 0 < W) :
    ∃ b : ℕ, (∑ i ∈ range (n+1), (U i).ρ) ≤
      C * W * ∑ m ∈ range b, H J (l+K+1+m) * (a⁻¹)^(K+1+m) := by
  have hp := zero_lt_one.trans ha
  let g := fun i => j i - (l+K+1)
  let b := (range (n+1)).sup g + 1
  have hg : ∀ i ∈ range (n+1), g i ∈ range b := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  have heq : ∀ m : ℕ, ∀ i ∈ (range (n+1)).filter (fun i => g i = m),
      j i = l+K+1+m := by
    intro m i hi
    obtain ⟨hi, hg'⟩ := mem_filter.mp hi
    rw [← hg']
    exact (Nat.add_sub_of_le (p i (Nat.le_of_lt_succ (mem_range.mp hi))).1).symm
  refine ⟨b, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg, Finset.mul_sum]
  apply sum_le_sum
  intro m _
  have sub : (range (n+1)).filter (fun i => g i = m) ⊆
      (range (n+1)).filter (fun i => j i = l+K+1+m) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, heq m i hi⟩
  have card_le := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (s.count (l+K+1+m))
  calc
    _ ≤ ∑ _i ∈ range (n+1) with g _i = m, W * (a⁻¹)^(K+1+m) := by
      apply sum_le_sum
      intro i hi
      have h₁ := (p i (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))).2
      rw [heq m i hi, show l+K+1+m-l = K+1+m by omega] at h₁
      exact h₁
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right card_le (by positivity)).trans_eq (by ring)

lemma Past.high (p : Past a W l K U n j) (ha : 1 < a) (hw : 0 < W)
    (h : Motion.Chain M U n) (hK : 2*M^4*W*(a⁻¹)^K ≤ 1) :
    ∀ i ≤ n, 2*M^4 ≤ (U i).ρ := by
  intro i hi
  have hp := zero_lt_one.trans ha
  have hr := (h.controlled i hi).freq_pos
  have hj := (p i hi).1
  rw [← one_mul (U i).ρ, ← mul_inv_le_iff₀ hr]
  calc
    2*M^4*(U i).ρ⁻¹ ≤ 2*M^4*(W*(a⁻¹)^(l-j i)) :=
      mul_le_mul_of_nonneg_left (p i hi).2 (by positivity)
    _ ≤ 2*M^4*W*(a⁻¹)^K := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ ha).le (by omega))
        (by positivity)
    _ ≤ 1 := hK

/-- Two-way high-frequency estimate for a finite stretch of past generations.
All jump costs are included, even when the reference time unit changes. -/
lemma Schedule.past_rate [Growth] (s : Schedule M D C V κ J U n j) (p : Past a W l K U n j)
    (ha : 1 < a) (hw : 0 < W) (hc : 0 < C) (hd : 0 < D) (hv : 0 ≤ V)
    (hδ : ∀ m, H J m * δ κ J m ≤ 1) (hK : 2*M^4*W*(a⁻¹)^K ≤ 1)
    {P : ℝ} (hP : (∑ m ∈ range (l-K), H J m * (a⁻¹)^(l-m)) ≤ P*(a⁻¹)^K*H J l)
    (hPK : Motion.fastFactor M D*C*W*P*(a⁻¹)^K ≤ α/16) :
    Distortion (2*M + α/16*H J l + M^4*(V*l))
      ((U 0).lengthAt 0) ((U n).lengthAt (U n).T) := by
  have hm := (s.controlled 0 (Nat.zero_le n)).start.Mpos
  have hf : 0 < Motion.fastFactor M D := by unfold Motion.fastFactor; positivity
  have hhp := p.high ha hw s.toChain hK
  apply (s.toChain.high hhp).mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (s.toChain.high_cost_le s.duration).trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (s.jump_sum p hv hδ) (by positivity))
  apply add_le_add le_rfl
  calc
    _ ≤ Motion.fastFactor M D * (C*W*(P*(a⁻¹)^K*H J l)) :=
      mul_le_mul_of_nonneg_left ((s.past_sum p ha hw).trans
        (mul_le_mul_of_nonneg_left hP (by positivity))) hf.le
    _ = Motion.fastFactor M D*C*W*P*(a⁻¹)^K*H J l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hPK (Gaussian.H_nonneg J l)

/-- A low-frequency tail needs no smallness assumption on coefficient jumps. -/
lemma Schedule.future_rate [Growth] (s : Schedule M D C V κ J U n j) (p : Future a W l K U n j)
    (ha : 1 < a) (hw : 0 < W) (hc : 0 < C) (hd : 0 < D)
    {Q : ℝ} (hQ : ∀ b : ℕ, (∑ m ∈ range b, H J (l+K+1+m) * (a⁻¹)^(K+1+m)) ≤
      Q*(1+(K:ℝ))^2*((a / Real.exp Growth.rate)⁻¹)^K*H J l)
    (hQK : M*D*C*W*Q*(1+(K:ℝ))^2*((a / Real.exp Growth.rate)⁻¹)^K ≤ α/16) :
    Distortion (α/16*H J l) ((U 0).lengthAt 0) ((U n).lengthAt (U n).T) := by
  have hm := (s.controlled 0 (Nat.zero_le n)).start.Mpos
  obtain ⟨b, hb⟩ := s.future_sum p ha hw
  apply s.toChain.low.mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ M*D * (∑ i ∈ range (n+1), (U i).ρ) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hp := (s.controlled i hi').freq_pos
      rw [mul_right_comm M D]
      exact mul_le_mul_of_nonneg_left (s.duration i hi') (by positivity)
    _ ≤ M*D*(C*W*(Q*(1+(K:ℝ))^2*((a / Real.exp Growth.rate)⁻¹)^K*H J l)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (hQ b) (by positivity)))
        (by positivity)
    _ = M*D*C*W*Q*(1+(K:ℝ))^2*((a / Real.exp Growth.rate)⁻¹)^K*H J l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hQK (Gaussian.H_nonneg J l)

private lemma absorb_endpoint [Growth] {B L p q r : ℝ} (hB : 0 < B) (hL : 0 ≤ L)
    (hm : 0 < M) (hα : 0 < α) (hJ : 1 ≤ J)
    (hbig : B + 2*M + L ≤ α * J / 16)
    (hr : r ≤ 2*M + α/16*H J l + L*l)
    (hp : p ≤ B * Real.exp (-α*H J l/2)) (hq : q ≤ Real.exp r * p) :
    q ≤ R α J l := by
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hl : (0 : ℝ) ≤ l := by positivity
  have hlin : B + 2*M + L*l ≤ α/16*H J l := by
    calc
      _ ≤ (B + 2*M + L) * ((J:ℝ) + l) := by
        nlinarith only [mul_nonneg hL (zero_le_one.trans hj),
          mul_le_mul_of_nonneg_left (show 1 ≤ (J:ℝ)+l by linarith) (show 0 ≤ B+2*M by positivity)]
      _ ≤ (α*((J:ℝ)+l)/16) * ((J:ℝ)+l) :=
        mul_le_mul_of_nonneg_right (hbig.trans (by nlinarith)) (by positivity)
      _ = α/16 * ((J:ℝ)+l)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Gaussian.H_sq_le J l) (by positivity)
  have hb : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  apply hq.trans
  calc
    _ ≤ Real.exp r * (Real.exp B * Real.exp (-α*H J l/2)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ ≤ R α J l := by
      rw [← Real.exp_add, ← Real.exp_add, R, Real.exp_le_exp]
      linarith only [hlin, hr, mul_nonneg hα.le (Gaussian.H_nonneg J l)]

/-- In the high-frequency past a vector is continued from the right endpoint.
In the low-frequency future the input is on the left. The same bounds apply
without any dependence on the cut-off or the number of generations. -/
def Propagates [Growth] (M D C V κ α a W B : ℝ) (K J : ℕ) :=
  ∀ ⦃l n : ℕ⦄ ⦃U : ℕ → Motion⦄ ⦃j : ℕ → ℕ⦄, Schedule M D C V κ J U n j →
    (Past a W l K U n j →
      (U n).lengthAt (U n).T ≤ B * Real.exp (-α*H J l/2) →
      (U 0).lengthAt 0 ≤ R α J l) ∧
    (Future a W l K U n j →
      (U 0).lengthAt 0 ≤ B * Real.exp (-α*H J l/2) →
      (U n).lengthAt (U n).T ≤ R α J l)

private lemma drop_factor {P : ℝ} (hp : 0 < P) (ha : 1 < a) :
    P * (a⁻¹)^K ≤ P * (1+(K:ℝ))^2 * (a⁻¹)^K := by
  have h₀ := zero_lt_one.trans ha
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right hp.le
  nlinarith [show (0:ℝ) ≤ K by positivity]

/-- Choice of constants in the order required for the infinite construction.
The width `K` is chosen from the coarse arc and frequency bounds. The possibly
large band constant `B` and the jump constant `V` are quantified *after*
`K`. Only the lower bound for `J` depends on these two constants. -/
theorem eventually_propagates [Growth] [Speed a] (hm : 0 < M) (hd : 0 < D) (hc : 0 < C)
    (hκ : 0 < κ) (hk : κ = Real.log a / 3) (hα : 0 < α) (ha : 1 < a) (hw : 0 < W) :
    ∀ᶠ K : ℕ in atTop, ∀ V : ℝ, 0 ≤ V → ∀ B : ℝ, 0 < B →
      ∀ᶠ J : ℕ in atTop, Propagates M D C V κ α a W B K J := by
  obtain ⟨P, hp, hP⟩ := Gaussian.past_bound ha
  obtain ⟨Q, hq, hQ⟩ := Gaussian.future_bound ha
  have ht : 0 < 2*M^4*W := by positivity
  have hf : 0 < Motion.fastFactor M D*C*W*P := by unfold Motion.fastFactor; positivity
  have hs : 0 < M*D*C*W*Q := by positivity
  filter_upwards [Gaussian.choose_band ht (show (0:ℝ) < 16 by norm_num) ha,
    Gaussian.choose_band hf hα ha, Gaussian.choose_band hs hα (Gaussian.speed_ratio ha)]
    with K hK hPK hQK
  have hsmall : 2*M^4*W*(a⁻¹)^K ≤ 1 :=
    (drop_factor ht ha).trans (hK.trans_eq (by norm_num))
  intro V hv B hB
  have htend : Tendsto (fun J : ℕ => α * (J:ℝ) / 16) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hα).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
    htend.eventually (eventually_ge_atTop (B + 2*M + M^4*V)),
    Gaussian.H_delta_small hκ (by rw [hk, Speed.slope_eq (a := a)]) zero_lt_one] with J hJ hbig hδ
  intro l n U j s
  have hv' : 0 ≤ M^4*V := by positivity
  constructor
  · intro p hx
    have hg := s.past_rate p ha hw hc hd hv hδ hsmall (hP J hJ l K)
      ((drop_factor hf ha).trans hPK)
    exact absorb_endpoint hB hv' hm hα hJ hbig (by rw [mul_assoc (M^4)]) hx hg.backward
  · intro p hx
    have hg := s.future_rate p ha hw hc hd (hQ J hJ l K) hQK
    exact absorb_endpoint hB hv' hm hα hJ hbig
      (by linarith [mul_nonneg hv' (show (0:ℝ) ≤ l by positivity)]) hx hg.forward

end Kirchhoff.Cascade.Far
