module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Slow passive propagation with varying return coefficients

The primitive of the centered coefficient vanishes at both endpoints.
A correction by this primitive removes the part of the energy derivative
linear in the frequency, up to a mismatch of the chosen and actual means.
The resulting two-sided bound works on every finite chain of returns, with
arbitrary coefficient jumps and changes of the time unit at joins.

The relative Gronwall and chaining lemmas below are adapted from Jianuo Xu,
Kirchhoff/Cascade/Far.lean at 4b330a2d82b80b1d2d35148af923ff28271aed96
in x-jn/kirchhoff-blowup (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Gevrey.Averaging

open Real Set Finset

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

/-- Turn a two-sided bound for squares into one for lengths. -/
theorem Distortion.sqrt {r p q : ℝ} (h : Distortion r p q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Distortion (r / 2) (√p) (√q) := by
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt hq, mul_pow,
      Real.sq_sqrt hp, pow_two, ← Real.exp_add, add_halves]
    exact h.forward
  · rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt hp, mul_pow,
      Real.sq_sqrt hq, pow_two, ← Real.exp_add, add_halves]
    exact h.backward

/-- Bounds on a positive stiffness and its reciprocal. -/
def Admissible (M b : ℝ) : Prop := M⁻¹ ≤ b ∧ b ≤ M

def sizeSq (x v : ℝ) := x ^ 2 + v ^ 2

def energy (b x v : ℝ) := b * x ^ 2 + v ^ 2

def modified (b ρ p x v : ℝ) := energy b x v - 2 * ρ * p * (x * v)

variable {M b a ρ p x v : ℝ}

theorem sizeSq_nonneg (x v : ℝ) : 0 ≤ sizeSq x v := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Admissible.pos (h : Admissible M b) (hM : 1 ≤ M) : 0 < b :=
  (inv_pos.mpr (zero_lt_one.trans_le hM)).trans_le h.1

theorem Admissible.diff (ha : Admissible M a) (hb : Admissible M b) (hM : 1 ≤ M) :
    |a - b| ≤ M := by
  rw [abs_le]
  constructor <;> linarith only [ha.pos hM, hb.pos hM, ha.2, hb.2]

theorem Admissible.energy_nonneg (hb : Admissible M b) (hM : 1 ≤ M) (x v : ℝ) :
    0 ≤ energy b x v :=
  add_nonneg (mul_nonneg (hb.pos hM).le (sq_nonneg x)) (sq_nonneg v)

theorem Admissible.energy_le (hb : Admissible M b) (hM : 1 ≤ M) (x v : ℝ) :
    energy b x v ≤ M * sizeSq x v := by
  rw [energy, sizeSq, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hb.2 (sq_nonneg _))
    (le_mul_of_one_le_left (sq_nonneg _) hM)

theorem Admissible.le_energy (hb : Admissible M b) (hM : 1 ≤ M) (x v : ℝ) :
    sizeSq x v ≤ M * energy b x v := by
  have hm := zero_lt_one.trans_le hM
  have h1 : 1 ≤ M * b := by
    simpa [hm.ne'] using mul_le_mul_of_nonneg_left hb.1 hm.le
  rw [energy, sizeSq, mul_add, ← mul_assoc]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) h1)
    (le_mul_of_one_le_left (sq_nonneg _) hM)

theorem Admissible.size_energy (hb : Admissible M b) (hM : 1 ≤ M) (x v : ℝ) :
    Distortion M (sizeSq x v) (energy b x v) := by
  have hm : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  exact ⟨(hb.energy_le hM x v).trans (mul_le_mul_of_nonneg_right hm (sizeSq_nonneg _ _)),
    (hb.le_energy hM x v).trans (mul_le_mul_of_nonneg_right hm (hb.energy_nonneg hM _ _))⟩

theorem Admissible.jump_le (ha : Admissible M a) (hM : 1 ≤ M) (b x v : ℝ) :
    energy b x v ≤ Real.exp (M * |b - a|) * energy a x v := by
  calc
    _ = energy a x v + (b - a) * x ^ 2 := by unfold energy; ring
    _ ≤ energy a x v + |b - a| * (M * energy a x v) :=
      add_le_add le_rfl (mul_le_mul (le_abs_self _) ((le_add_of_nonneg_right
        (sq_nonneg v)).trans (ha.le_energy hM x v)) (sq_nonneg x) (abs_nonneg _))
    _ = (M * |b - a| + 1) * energy a x v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (ha.energy_nonneg hM _ _)

theorem Admissible.jump (ha : Admissible M a) (hb : Admissible M b) (hM : 1 ≤ M)
    (x v : ℝ) : Distortion (M * |b - a|) (energy a x v) (energy b x v) := by
  refine ⟨ha.jump_le hM b x v, ?_⟩
  rw [abs_sub_comm]
  exact hb.jump_le hM a x v

theorem cross_le (x v : ℝ) : |x * v| ≤ sizeSq x v := by
  rw [sizeSq, abs_le]
  constructor <;> nlinarith [sq_nonneg (x+v), sq_nonneg (x-v)]

theorem Admissible.le_modified (hb : Admissible M b) (hM : 1 ≤ M)
    (hρ : 0 ≤ ρ) (hs : 4 * M ^ 3 * ρ ≤ 1) (hp : |p| ≤ M ^ 2) (x v : ℝ) :
    sizeSq x v ≤ 2 * M * modified b ρ p x v := by
  have hm := zero_lt_one.trans_le hM
  have hc : M * (2 * ρ * p * (x * v)) ≤ (1 / 2 : ℝ) * sizeSq x v := by
    calc
      _ ≤ |M * (2 * ρ * p * (x * v))| := le_abs_self _
      _ = M * (2 * ρ * |p| * |x * v|) := by
        rw [abs_mul, abs_of_pos hm, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ρ)]
      _ ≤ M * (2 * ρ * M ^ 2 * sizeSq x v) := by
        gcongr
        exact cross_le _ _
      _ = (4 * M ^ 3 * ρ / 2) * sizeSq x v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hs]) (sizeSq_nonneg _ _)
  unfold modified
  linarith only [hb.le_energy hM x v, hc]

/-- A passive pair on one time interval. The coefficient is allowed to come
from a different pair or from a trial that has not yet been matched. -/
structure Arc where
  ρ : ℝ
  T : ℝ
  c : ℝ → ℝ
  x : ℝ → ℝ
  v : ℝ → ℝ

namespace Arc

/-- The value at a degenerate arc is defined to preserve the coefficient bounds. -/
def mean (u : Arc) : ℝ := if u.T = 0 then u.c 0 else (∫ t in 0..u.T, u.c t) / u.T

def primitive (u : Arc) (t : ℝ) : ℝ := t * u.mean - ∫ s in 0..t, u.c s

def S (u : Arc) (t : ℝ) := sizeSq (u.x t) (u.v t)
def E (u : Arc) (b t : ℝ) := energy b (u.x t) (u.v t)
def D (u : Arc) (b t : ℝ) := modified b u.ρ (u.primitive t) (u.x t) (u.v t)

def rate (u : Arc) (M b : ℝ) := 4 * M * u.ρ * |b - u.mean| + 4 * M ^ 4 * u.ρ ^ 2

def Small (u : Arc) (M : ℝ) : Prop := 4 * M ^ 3 * u.ρ ≤ 1

structure Valid (M : ℝ) (u : Arc) : Prop where
  one : 1 ≤ M
  freq : 0 ≤ u.ρ
  time : 0 ≤ u.T
  stop : u.T ≤ M
  continuous : Continuous u.c
  bound : ∀ t ∈ Icc 0 u.T, Admissible M (u.c t)
  dx : ∀ t ∈ Icc 0 u.T, HasDerivAt u.x (u.ρ * u.v t) t
  dv : ∀ t ∈ Icc 0 u.T, HasDerivAt u.v (-u.ρ * u.c t * u.x t) t

variable {u : Arc}

@[simp] theorem primitive_zero (u : Arc) : u.primitive 0 = 0 := by simp [primitive]

@[simp] theorem primitive_end (u : Arc) : u.primitive u.T = 0 := by
  by_cases h : u.T = 0
  · rw [h, primitive_zero]
  rw [primitive, mean, ite_eq_right h, mul_div_cancel₀ _ h, sub_self]

theorem Valid.mean_bounds (h : Valid M u) : Admissible M u.mean := by
  rcases h.time.eq_or_lt with ht | ht
  · rw [mean, ite_eq_left ht.symm]
    exact h.bound _ (left_mem_Icc.mpr h.time)
  rw [mean, ite_eq_right ht.ne']
  have hi := h.continuous.intervalIntegrable 0 u.T (μ := MeasureTheory.volume)
  constructor
  · apply (le_div_iff₀ ht).mpr
    have hle := intervalIntegral.integral_mono_on ht.le
      (intervalIntegrable_const (c := M⁻¹)) hi (fun t h' => (h.bound t h').1)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle
  · apply (div_le_iff₀ ht).mpr
    have hle := intervalIntegral.integral_mono_on ht.le hi
      (intervalIntegrable_const (c := M)) (fun t h' => (h.bound t h').2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hle

theorem Valid.deriv_primitive (h : Valid M u) (t : ℝ) :
    HasDerivAt u.primitive (u.mean - u.c t) t := by
  apply (((hasDerivAt_id' t).mul_const u.mean).fun_sub
    (intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable 0 t)
      h.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt)).congr_deriv
  ring

theorem Valid.primitive_bound (h : Valid M u) {t : ℝ} (ht : t ∈ Icc 0 u.T) :
    |u.primitive t| ≤ M ^ 2 := by
  have hd : ∀ s ∈ Icc 0 u.T,
      HasDerivWithinAt u.primitive (u.mean - u.c s) (Icc 0 u.T) s :=
    fun s _ => (h.deriv_primitive s).hasDerivWithinAt
  have hb : ∀ s ∈ Ico 0 u.T, ‖u.mean - u.c s‖ ≤ M := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact h.mean_bounds.diff (h.bound _ ⟨hs.1, hs.2.le⟩) h.one
  have h₀ := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ht
  have hm := zero_lt_one.trans_le h.one
  simpa only [Real.norm_eq_abs, primitive_zero, sub_zero, pow_two] using
    h₀.trans (mul_le_mul_of_nonneg_left
      (show t - 0 ≤ M by simpa only [sub_zero] using ht.2.trans h.stop) hm.le)

/-- After centering, a fixed choice of reference stiffness leaves just
the difference of that stiffness and the mean in the linear term. -/
def derivative (u : Arc) (b t : ℝ) :=
  2 * u.ρ * (b - u.mean) * (u.x t * u.v t) -
    2 * u.ρ ^ 2 * u.primitive t * (u.v t ^ 2 - u.c t * u.x t ^ 2)

theorem Valid.deriv_modified (h : Valid M u) (b : ℝ) {t : ℝ} (ht : t ∈ Icc 0 u.T) :
    HasDerivAt (u.D b) (u.derivative b t) t := by
  have hx := h.dx t ht
  have hv := h.dv t ht
  apply ((((hx.fun_pow 2).const_mul b).fun_add (hv.fun_pow 2)).fun_sub
    (((h.deriv_primitive t).const_mul (2 * u.ρ)).fun_mul (hx.fun_mul hv))).congr_deriv
  unfold derivative
  ring

theorem Valid.derivative_bound (h : Valid M u) (hb : Admissible M b)
    (hs : u.Small M) {t : ℝ} (ht : t ∈ Icc 0 u.T) :
    |u.derivative b t| ≤ u.rate M b * u.D b t := by
  have hm := zero_lt_one.trans_le h.one
  have hρ := h.freq
  have hc := h.bound t ht
  have hp := h.primitive_bound ht
  have hq : |u.v t ^ 2 - u.c t * u.x t ^ 2| ≤ M * u.S t := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (mul_nonneg (hc.pos h.one).le (sq_nonneg _)), add_comm]
    exact hc.energy_le h.one _ _
  have hd : u.S t ≤ 2 * M * u.D b t := hb.le_modified h.one h.freq hs hp _ _
  calc
    _ ≤ |2 * u.ρ * (b - u.mean) * (u.x t * u.v t)| +
        |2 * u.ρ ^ 2 * u.primitive t * (u.v t ^ 2 - u.c t * u.x t ^ 2)| := abs_sub _ _
    _ ≤ 2 * u.ρ * |b - u.mean| * u.S t + 2 * u.ρ ^ 2 * M ^ 2 * (M * u.S t) := by
      simp only [abs_mul, abs_of_nonneg hρ, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_nonneg (sq_nonneg u.ρ)]
      apply add_le_add
      · rw [← abs_mul (u.x _) (u.v _)]
        exact mul_le_mul_of_nonneg_left (cross_le _ _) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * u.ρ ^ 2)) hq
          (abs_nonneg _) (by positivity)
    _ = (2 * u.ρ * |b - u.mean| + 2 * u.ρ ^ 2 * M ^ 3) * u.S t := by ring
    _ ≤ (2 * u.ρ * |b - u.mean| + 2 * u.ρ ^ 2 * M ^ 3) * (2 * M * u.D b t) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by unfold rate; ring

/-- A full return costs a quadratic frequency term and a linear term
proportional to its mean mismatch. Both bounds include the zero solution. -/
theorem Valid.averaged (h : Valid M u) (hs : u.Small M) (hb : Admissible M b) :
    Distortion (u.rate M b * u.T) (u.E b 0) (u.E b u.T) := by
  have hd := Distortion.of_deriv (Y := u.D b) (Z := u.derivative b) h.time
    (fun _ ht => h.deriv_modified b ht) (fun _ ht => h.derivative_bound hb hs ht)
  simpa only [D, E, modified, primitive_end, primitive_zero, mul_zero, zero_mul, sub_zero] using hd

theorem Valid.averaged_mean (h : Valid M u) (hs : u.Small M) :
    Distortion (4 * M ^ 4 * u.ρ ^ 2 * u.T) (u.E u.mean 0) (u.E u.mean u.T) := by
  simpa only [rate, sub_self, abs_zero, mul_zero, zero_add] using h.averaged hs h.mean_bounds

/-- A coarse bound, valid at all frequencies and on partial arcs. -/
theorem Valid.raw (h : Valid M u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ u.T) :
    Distortion (2 * M * u.ρ * (t - s)) (u.S s) (u.S t) := by
  have hin : Icc s t ⊆ Icc 0 u.T := Icc_subset_Icc hs ht
  refine Distortion.of_deriv (Y := u.S)
    (Z := fun r => 2 * u.ρ * (1 - u.c r) * (u.x r * u.v r)) hst ?_ ?_
  · intro r hr
    apply (((h.dx r (hin hr)).fun_pow 2).fun_add
      ((h.dv r (hin hr)).fun_pow 2)).congr_deriv
    ring
  intro r hr
  have hc := h.bound r (hin hr)
  have hρ := h.freq
  have hm := zero_lt_one.trans_le h.one
  have h₁ : |1 - u.c r| ≤ M := by
    rw [abs_le]
    constructor <;> linarith only [hc.pos h.one, hc.2, h.one]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * u.ρ), mul_right_comm 2 M u.ρ]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) (cross_le _ _)
    (abs_nonneg _) (by positivity)

end Arc

/-- The index n is the last arc of a nonempty chain. The vector, in the
original pair coordinates, is the only quantity preserved across joins. -/
structure Chain (M : ℝ) (U : ℕ → Arc) (n : ℕ) : Prop where
  valid : ∀ i ≤ n, Arc.Valid M (U i)
  join : ∀ i < n, (U i).x (U i).T = (U (i+1)).x 0 ∧ (U i).v (U i).T = (U (i+1)).v 0

def variation (B : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, |B (i+1) - B i|

def mismatch (U : ℕ → Arc) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), |B i - (U i).mean|

def weightedCost (M : ℝ) (U : ℕ → Arc) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (n+1), (U i).rate M (B i) * (U i).T) + M * variation B n

def crudeCost (M : ℝ) (U : ℕ → Arc) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), 2 * M * (U i).ρ * (U i).T

namespace Chain

variable {U : ℕ → Arc} {n : ℕ} {B : ℕ → ℝ}

theorem one (h : Chain M U n) : 1 ≤ M := (h.valid 0 (Nat.zero_le _)).one

theorem weighted (h : Chain M U n) (hs : ∀ i ≤ n, (U i).Small M)
    (hb : ∀ i ≤ n, Admissible M (B i)) :
    Distortion (weightedCost M U B n) ((U 0).E (B 0) 0) ((U n).E (B n) (U n).T) := by
  unfold weightedCost variation
  rw [Finset.mul_sum]
  apply Distortion.chain (f := fun i => (U i).E (B i) 0) (g := fun i => (U i).E (B i) (U i).T)
  · intro i hi
    exact (h.valid i hi).averaged (hs i hi) (hb i hi)
  · intro i hi
    unfold Arc.E
    rw [(h.join i hi).1, (h.join i hi).2]
    exact (hb i hi.le).jump (hb (i+1) hi) h.one _ _

theorem averaged (h : Chain M U n) (hs : ∀ i ≤ n, (U i).Small M)
    (hb : ∀ i ≤ n, Admissible M (B i)) :
    Distortion (2 * M + weightedCost M U B n) ((U 0).S 0) ((U n).S (U n).T) := by
  have h0 := (hb 0 (Nat.zero_le _)).size_energy h.one ((U 0).x 0) ((U 0).v 0)
  have hn := (hb n le_rfl).size_energy h.one ((U n).x (U n).T) ((U n).v (U n).T)
  rw [show 2 * M + weightedCost M U B n = M + weightedCost M U B n + M by ring]
  exact (h0.trans (h.weighted hs hb)).trans hn.symm

theorem raw (h : Chain M U n) :
    Distortion (crudeCost M U n) ((U 0).S 0) ((U n).S (U n).T) := by
  have ha : ∀ i ≤ n, Distortion (2 * M * (U i).ρ * (U i).T)
      ((U i).S 0) ((U i).S (U i).T) := by
    intro i hi
    have hv := h.valid i hi
    simpa only [sub_zero] using hv.raw le_rfl hv.time le_rfl
  have hj : ∀ i < n, Distortion 0 ((U i).S (U i).T) ((U (i+1)).S 0) := by
    intro i hi
    unfold Arc.S
    rw [(h.join i hi).1, (h.join i hi).2]
    exact Distortion.refl _
  simpa only [sum_const_zero, add_zero, crudeCost] using Distortion.chain (w := fun _ => 0) ha hj

theorem combined (h : Chain M U n) (hs : ∀ i ≤ n, (U i).Small M)
    (hb : ∀ i ≤ n, Admissible M (B i)) :
    Distortion (min (crudeCost M U n) (2 * M + weightedCost M U B n))
      ((U 0).S 0) ((U n).S (U n).T) := by
  rcases le_total (crudeCost M U n) (2 * M + weightedCost M U B n) with hle | hle
  · rw [min_eq_left hle]
    exact h.raw
  · rw [min_eq_right hle]
    exact h.averaged hs hb

variable {H D V : ℝ}

theorem crudeCost_le (h : Chain M U n) (hr : ∀ i ≤ n, (U i).ρ ≤ ρ)
    (hc : ↑(n + 1) ≤ H) :
    crudeCost M U n ≤ 2 * M ^ 2 * (ρ * H) := by
  have hm := zero_lt_one.trans_le h.one
  have hρ := (h.valid 0 (Nat.zero_le _)).freq.trans (hr 0 (Nat.zero_le _))
  calc
    _ ≤ ∑ _i ∈ range (n + 1), 2 * M * ρ * M := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hr i hi') (by positivity))
        (h.valid i hi').stop (h.valid i hi').time (by positivity)
    _ = ↑(n + 1) * (2 * M * ρ * M) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ H * (2 * M * ρ * M) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem weightedCost_le (h : Chain M U n) (hr : ∀ i ≤ n, (U i).ρ ≤ ρ)
    (hc : ↑(n + 1) ≤ H) (hmismatch : mismatch U B n ≤ D) (hvar : variation B n ≤ V) :
    weightedCost M U B n ≤ 4 * M ^ 2 * ρ * D + 4 * M ^ 5 * ρ ^ 2 * H + M * V := by
  have hm := zero_lt_one.trans_le h.one
  have hρ := (h.valid 0 (Nat.zero_le _)).freq.trans (hr 0 (Nat.zero_le _))
  apply add_le_add _ (mul_le_mul_of_nonneg_left hvar hm.le)
  calc
    _ ≤ ∑ i ∈ range (n + 1), (4 * M ^ 2 * ρ * |B i - (U i).mean| + 4 * M ^ 5 * ρ ^ 2) := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have hv := h.valid i hi'
      have hρ' := hv.freq
      calc
        _ ≤ (4 * M * ρ * |B i - (U i).mean| + 4 * M ^ 4 * ρ ^ 2) * M := by
          apply mul_le_mul _ hv.stop hv.time (by positivity)
          unfold Arc.rate
          gcongr <;> exact hr i hi'
        _ = _ := by ring
    _ = 4 * M ^ 2 * ρ * mismatch U B n + 4 * M ^ 5 * ρ ^ 2 * ↑(n + 1) := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul,
        mul_comm (↑(n+1) : ℝ)]
      rfl
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmismatch (by positivity))
      (mul_le_mul_of_nonneg_left hc (by positivity))

theorem subchain (h : Chain M U n) {i m : ℕ} (hi : i + m ≤ n) :
    Chain M (fun k => U (i+k)) m := by
  constructor
  · intro k hk
    exact h.valid _ ((Nat.add_le_add_left hk i).trans hi)
  · intro k hk
    exact h.join _ (lt_of_lt_of_le (Nat.add_lt_add_left hk i) hi)

end Chain

/-- Cost in squared Euclidean length, for a generation containing at most H
arcs of frequencies at most ρ. V bounds variation of the *chosen* reference
stiffness. D bounds its total absolute discrepancy from the true arc means.
The term involving V is paid at most once per generation. -/
def generationCost (M ρ H V D : ℝ) :=
  (2 * M ^ 2 + 2 * M + M * V) * min 1 (ρ * H) +
    4 * M ^ 2 * ρ * D + 8 * M ^ 5 * ρ ^ 2 * H

theorem variation_nonneg (B : ℕ → ℝ) (n : ℕ) : 0 ≤ variation B n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mismatch_nonneg (U : ℕ → Arc) (B : ℕ → ℝ) (n : ℕ) : 0 ≤ mismatch U B n :=
  sum_nonneg fun _ _ => abs_nonneg _

namespace Chain

variable {U : ℕ → Arc} {n : ℕ} {B : ℕ → ℝ} {H D V : ℝ}

/-- Slow-mode loss on a full or partial generation. For frequencies beyond
the smallness threshold the last term absorbs the raw bound, giving a
statement without any separate smallness hypothesis. -/
theorem generation (h : Chain M U n) (hb : ∀ i ≤ n, Admissible M (B i))
    (hr : ∀ i ≤ n, (U i).ρ ≤ ρ) (hc : ↑(n + 1) ≤ H)
    (hmismatch : mismatch U B n ≤ D) (hvar : variation B n ≤ V) :
    Distortion (generationCost M ρ H V D) ((U 0).S 0) ((U n).S (U n).T) := by
  have hm := zero_lt_one.trans_le h.one
  have hρ := (h.valid 0 (Nat.zero_le _)).freq.trans (hr 0 (Nat.zero_le _))
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hc
  have hV := (variation_nonneg B n).trans hvar
  have hD := (mismatch_nonneg U B n).trans hmismatch
  have hp : 0 ≤ (U 0).S 0 := sizeSq_nonneg _ _
  have hq : 0 ≤ (U n).S (U n).T := sizeSq_nonneg _ _
  have raw' := h.raw.mono hp hq (h.crudeCost_le hr hc)
  unfold generationCost
  rcases le_total (ρ * H) 1 with ht | ht
  · rw [min_eq_right ht]
    apply raw'.mono hp hq
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith only [hm, mul_nonneg hm.le hV]) (by positivity)
  rw [min_eq_left ht]
  rcases le_total (4 * M ^ 3 * ρ) 1 with hs | hs
  · have hsmall : ∀ i ≤ n, (U i).Small M := fun i hi =>
      (mul_le_mul_of_nonneg_left (hr i hi) (by positivity : 0 ≤ 4 * M ^ 3)).trans hs
    apply (h.averaged hsmall hb).mono hp hq
    have hw := h.weightedCost_le hr hc hmismatch hvar
    linarith only [hw, sq_nonneg M, show 0 ≤ M ^ 5 * ρ ^ 2 * H by positivity]
  · apply raw'.mono hp hq
    have hx := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * M ^ 2 * (ρ * H))
    linarith only [hx, show 0 ≤ (2 * M ^ 2 + 2 * M + M * V) by positivity,
      show 0 ≤ 4 * M ^ 2 * ρ * D by positivity]

/-- Taking the actual mean on every step gives the variation formulation. -/
theorem byMeans (h : Chain M U n) (hr : ∀ i ≤ n, (U i).ρ ≤ ρ)
    (hc : ↑(n + 1) ≤ H) (hvar : variation (fun i => (U i).mean) n ≤ V) :
    Distortion ((2 * M ^ 2 + 2 * M + M * V) * min 1 (ρ * H) + 8 * M ^ 5 * ρ ^ 2 * H)
      ((U 0).S 0) ((U n).S (U n).T) := by
  have hd : mismatch U (fun i => (U i).mean) n ≤ 0 := by simp [mismatch]
  simpa only [generationCost, mul_zero, add_zero] using
    h.generation (fun i hi => (h.valid i hi).mean_bounds) hr hc hd hvar

/-- A constant reference stiffness on a half-stay needs no variation
estimate for the actual means. -/
theorem byConstant (h : Chain M U n) (hb : Admissible M b)
    (hr : ∀ i ≤ n, (U i).ρ ≤ ρ) (hc : ↑(n + 1) ≤ H)
    (hmismatch : (∑ i ∈ range (n+1), |b - (U i).mean|) ≤ D) :
    Distortion (generationCost M ρ H 0 D) ((U 0).S 0) ((U n).S (U n).T) :=
  h.generation (B := fun _ => b) (fun _ _ => hb) hr hc hmismatch (by simp [variation])

end Chain

/-- Compose any finite list of complete or partial generations in their own
time units. At the boundaries only equality of squared lengths is needed. -/
theorem product {U : ℕ → ℕ → Arc} {N : ℕ} {n : ℕ → ℕ}
    {B : ℕ → ℕ → ℝ} {r H V D : ℕ → ℝ}
    (h : ∀ j ≤ N, Chain M (U j) (n j))
    (hj : ∀ j < N, (U j (n j)).S (U j (n j)).T = (U (j+1) 0).S 0)
    (hb : ∀ j ≤ N, ∀ i ≤ n j, Admissible M (B j i))
    (hr : ∀ j ≤ N, ∀ i ≤ n j, (U j i).ρ ≤ r j)
    (hc : ∀ j ≤ N, ↑(n j + 1) ≤ H j)
    (hmismatch : ∀ j ≤ N, mismatch (U j) (B j) (n j) ≤ D j)
    (hvar : ∀ j ≤ N, variation (B j) (n j) ≤ V j) :
    Distortion (∑ j ∈ range (N + 1), generationCost M (r j) (H j) (V j) (D j))
      ((U 0 0).S 0) ((U N (n N)).S (U N (n N)).T) := by
  have ha : ∀ j ≤ N, Distortion (generationCost M (r j) (H j) (V j) (D j))
      ((U j 0).S 0) ((U j (n j)).S (U j (n j)).T) :=
    fun j hj' => (h j hj').generation (hb j hj') (hr j hj') (hc j hj')
      (hmismatch j hj') (hvar j hj')
  have he : ∀ j < N, Distortion 0 ((U j (n j)).S (U j (n j)).T) ((U (j+1) 0).S 0) := by
    intro j hj'
    rw [hj j hj']
    exact Distortion.refl _
  simpa only [sum_const_zero, add_zero] using Distortion.chain (w := fun _ => 0) ha he

end Kirchhoff.Gevrey.Averaging

#print axioms Kirchhoff.Gevrey.Averaging.Arc.Valid.averaged
#print axioms Kirchhoff.Gevrey.Averaging.Arc.Valid.averaged_mean
#print axioms Kirchhoff.Gevrey.Averaging.Chain.generation
#print axioms Kirchhoff.Gevrey.Averaging.Chain.byMeans
#print axioms Kirchhoff.Gevrey.Averaging.Chain.byConstant
#print axioms Kirchhoff.Gevrey.Averaging.product
