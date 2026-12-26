module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Kirchhoff.Slow.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The exact equations for a pair of nearby frequencies

The state is `((q, (θ, ℓ)), y)`. The first axis carries frequency `h`,
its duplicate carries `(1 + ε²) h`, and the other oscillator carries
`g + ε² δ`. The formulas also define a smooth vector field at zero
detuning. They involve only the squared length of the large axis and
the difference of the two squared lengths in denominators.

The proof of the change of variables uses the two scalar constraints on
the auxiliary column. This avoids division by the small parameter. The
order-two remainders are given explicitly, including the one for the energy.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Kirchhoff.Slow.Rotation

open Coordinates hiding sq


abbrev State := Point × Pair

/-- Phase velocity of a single mode in a prescribed stiffness. -/
def osc (h c : ℝ) (q : Pair) : Pair := (h * q.2, -h * c * q.1)

/-- Common coefficient of the unlifted system. -/
def base (β : ℝ) (q y : Pair) : ℝ := β + (q.1 ^ 2 + y.1 ^ 2)

/-- Physical three-mode field. The coordinates are the two nearby modal pairs
followed by the unchanged pair. -/
def physical (β h g δ ε : ℝ) (w : State) : State :=
  let c := β + (w.1.1.1 ^ 2 + w.1.2.1 ^ 2 + w.2.1 ^ 2)
  ((osc h c w.1.1, osc ((1 + ε ^ 2) * h) c w.1.2), osc (g + ε ^ 2 * δ) c w.2)

def lift (ε : ℝ) (z : State) : State := (chart ε z.1, z.2)

/-- The coefficient expressed in the moving frame. -/
def coeff (β ε : ℝ) (z : State) : ℝ :=
  base β z.1.1 z.2 + (aux ε z.1.1 z.1.2.2).1 ^ 2

def gap (ε : ℝ) (z : State) : ℝ :=
  Coordinates.sq z.1.1 - Coordinates.sq (aux ε z.1.1 z.1.2.2)

/-- The detuning term in the differentiated orthogonality constraint. -/
def drift (h c θ : ℝ) (q p : Pair) : ℝ :=
  let u := osc h c (mix θ q p).2
  sin θ * dot u p + cos θ * dot q u

/-- Exact angular speed, obtained by imposing `(q · p)' = 0`. -/
def angle (h c ε θ : ℝ) (q p : Pair) : ℝ :=
  (dot (osc h c q) p + dot q (osc h c p) + ε ^ 2 * drift h c θ q p) /
    (Coordinates.sq q - Coordinates.sq p)

/-- Exact rate of change of the determinant divided by the detuning.
This polynomial expression remains defined at zero. -/
def moment (h c ε θ : ℝ) (q p : Pair) : ℝ :=
  let w := mix θ q p
  (-ε) * h * (w.1.2 * w.2.2 + c * w.1.1 * w.2.1)

def large (h c ε θ wθ : ℝ) (q p : Pair) : Pair :=
  osc h c q + wθ • p + (ε ^ 2 * sin θ) • osc h c (mix θ q p).2

def small (h c ε θ wθ : ℝ) (q p : Pair) : Pair :=
  osc h c p - wθ • q + (ε ^ 2 * cos θ) • osc h c (mix θ q p).2

/-- The exact vector field in lifted coordinates. -/
def field (β h g δ ε : ℝ) (z : State) : State :=
  let q := z.1.1
  let θ := z.1.2.1
  let p := aux ε q z.1.2.2
  let c := coeff β ε z
  let wθ := angle h c ε θ q p
  ((large h c ε θ wθ q p, (wθ, moment h c ε θ q p)), osc (g + ε ^ 2 * δ) c z.2)

theorem mix_positions (θ : ℝ) (q p : Pair) :
    (mix θ q p).1.1 ^ 2 + (mix θ q p).2.1 ^ 2 = q.1 ^ 2 + p.1 ^ 2 := by
  simp only [mix, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_add]
  linear_combination (q.1 ^ 2 + p.1 ^ 2) * sin_sq_add_cos_sq θ

theorem mix_velocities (θ : ℝ) (q p : Pair) :
    (mix θ q p).1.2 ^ 2 + (mix θ q p).2.2 ^ 2 = q.2 ^ 2 + p.2 ^ 2 := by
  simp only [mix, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Prod.snd_add]
  linear_combination (q.2 ^ 2 + p.2 ^ 2) * sin_sq_add_cos_sq θ

theorem coeff_eq (β ε : ℝ) (z : State) :
    β + ((lift ε z).1.1.1 ^ 2 + (lift ε z).1.2.1 ^ 2 + (lift ε z).2.1 ^ 2) =
      coeff β ε z := by
  simp only [lift, chart, mix_positions, coeff, base]
  ring

theorem physical_lift (β h g δ ε : ℝ) (z : State) :
    physical β h g δ ε (lift ε z) =
      ((osc h (coeff β ε z) (chart ε z.1).1,
        osc ((1 + ε ^ 2) * h) (coeff β ε z) (chart ε z.1).2),
        osc (g + ε ^ 2 * δ) (coeff β ε z) z.2) := by
  unfold physical
  rw [coeff_eq]
  rfl

/-- With this angular velocity, the prescribed rates preserve the
orthogonality of the columns. -/
theorem angle_constraint (h c ε θ : ℝ) (q p : Pair)
    (hg : Coordinates.sq q - Coordinates.sq p ≠ 0) :
    dot (large h c ε θ (angle h c ε θ q p) q p) p +
      dot q (small h c ε θ (angle h c ε θ q p) q p) = 0 := by
  have hwθ : angle h c ε θ q p * (Coordinates.sq q - Coordinates.sq p) =
      dot (osc h c q) p + dot q (osc h c p) + ε ^ 2 * drift h c θ q p :=
    div_mul_cancel₀ _ hg
  simp only [large, small, drift, dot, Coordinates.sq, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add] at hwθ ⊢
  linear_combination -hwθ

/-- The determinant equation only sees the frequency difference. -/
theorem moment_constraint (h c ε θ wθ : ℝ) (q p : Pair) :
    det (large h c ε θ wθ q p) p + det q (small h c ε θ wθ q p) =
      ε * moment h c ε θ q p := by
  simp only [large, small, moment, det, osc, mix, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  ring

/-- The rotation recovers both physical modal derivatives exactly. -/
theorem mix_rates (h c ε θ wθ : ℝ) (q p : Pair) :
    let Q := large h c ε θ wθ q p
    let P := small h c ε θ wθ q p
    (cos θ • Q + (-sin θ * wθ) • q - (sin θ • P + (cos θ * wθ) • p),
     sin θ • Q + (cos θ * wθ) • q + (cos θ • P + (-sin θ * wθ) • p)) =
      (osc h c (mix θ q p).1, osc ((1 + ε ^ 2) * h) c (mix θ q p).2) := by
  ext <;> simp only [large, small, osc, mix, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  · ring
  · ring
  · linear_combination ε ^ 2 * h * (sin θ * q.2 + cos θ * p.2) * sin_sq_add_cos_sq θ
  · linear_combination -ε ^ 2 * h * c * (sin θ * q.1 + cos θ * p.1) * sin_sq_add_cos_sq θ


section Derivatives

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hfst {f : ℝ → E × F} {x : ℝ} {f' : E × F}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => (f t).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt x hf

private theorem hsnd {f : ℝ → E × F} {x : ℝ} {f' : E × F}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => (f t).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt x hf

variable {q p : ℝ → Pair} {ℓ θ : ℝ → ℝ} {t : ℝ} {Q P : Pair} {L W : ℝ}

private theorem dot_deriv (hq : HasDerivAt q Q t) (hp : HasDerivAt p P t) :
    HasDerivAt (fun u => dot (q u) (p u)) (dot Q (p t) + dot (q t) P) t := by
  apply (((hfst hq).mul (hfst hp)).add ((hsnd hq).mul (hsnd hp))).congr_deriv
  dsimp [dot]
  ring

private theorem det_deriv (hq : HasDerivAt q Q t) (hp : HasDerivAt p P t) :
    HasDerivAt (fun u => det (q u) (p u)) (det Q (p t) + det (q t) P) t := by
  apply (((hfst hq).mul (hsnd hp)).sub ((hsnd hq).mul (hfst hp))).congr_deriv
  dsimp [det]
  ring

private theorem aux_deriv_unique (ε : ℝ) (hq : HasDerivAt q Q t) (hl : HasDerivAt ℓ L t)
    (hn : Coordinates.sq (q t) ≠ 0)
    (ha : dot Q (aux ε (q t) (ℓ t)) + dot (q t) P = 0)
    (hd : det Q (aux ε (q t) (ℓ t)) + det (q t) P = ε * L) :
    HasDerivAt (fun u => aux ε (q u) (ℓ u)) P t := by
  let f := fun u => aux ε (q u) (ℓ u)
  have hsq : DifferentiableAt ℝ (fun u => Coordinates.sq (q u)) t :=
    ((hfst hq).differentiableAt.pow 2).add ((hsnd hq).differentiableAt.pow 2)
  have hf : DifferentiableAt ℝ f t :=
    ((hl.differentiableAt.const_mul ε).div hsq hn).smul
      ((hsnd hq).differentiableAt.neg.prodMk (hfst hq).differentiableAt)
  have h0 : dot Q (f t) + dot (q t) (deriv f t) = 0 := by
    apply (dot_deriv hq hf.hasDerivAt).unique
    simpa only [f, dot_aux] using (hasDerivAt_const t (0 : ℝ))
  have h1 : det Q (f t) + det (q t) (deriv f t) = ε * L := by
    apply (det_deriv hq hf.hasDerivAt).unique
    apply (hl.const_mul ε).congr_of_eventuallyEq
    filter_upwards [hsq.continuousAt.eventually_ne hn] with u hu
    exact det_aux ε hu (ℓ u)
  apply hf.hasDerivAt.congr_deriv
  have h2 : dot (q t) (deriv f t) = dot (q t) P := add_left_cancel (h0.trans ha.symm)
  have h3 : det (q t) (deriv f t) = det (q t) P := add_left_cancel (h1.trans hd.symm)
  unfold dot at h2
  unfold det at h3
  apply Prod.ext <;> apply mul_left_cancel₀ hn <;> unfold Coordinates.sq
  · linear_combination (q t).1 * h2 - (q t).2 * h3
  · linear_combination (q t).2 * h2 + (q t).1 * h3

private theorem mix_deriv (hq : HasDerivAt q Q t) (hp : HasDerivAt p P t)
    (hθ : HasDerivAt θ W t) :
    HasDerivAt (fun u => mix (θ u) (q u) (p u))
      (cos (θ t) • Q + (-sin (θ t) * W) • q t -
        (sin (θ t) • P + (cos (θ t) * W) • p t),
       sin (θ t) • Q + (cos (θ t) * W) • q t +
        (cos (θ t) • P + (-sin (θ t) * W) • p t)) t :=
  ((hθ.cos.smul hq).sub (hθ.sin.smul hp)).prodMk
    ((hθ.sin.smul hq).add (hθ.cos.smul hp))

/-- An integral curve of the extended field gives a genuine solution of
the three-mode equation. The argument also works at zero detuning. -/
theorem pushforward {β h g δ ε : ℝ} {z : ℝ → State}
    (hz : HasDerivAt z (field β h g δ ε (z t)) t)
    (hn : Coordinates.sq (z t).1.1 ≠ 0) (hg : gap ε (z t) ≠ 0) :
    HasDerivAt (fun u => lift ε (z u)) (physical β h g δ ε (lift ε (z t))) t := by
  let c := coeff β ε (z t)
  let a := (z t).1.2.1
  let x := (z t).1.1
  let b := aux ε x (z t).1.2.2
  let m := angle h c ε a x b
  have hq := hfst (hfst hz)
  have hθ := hfst (hsnd (hfst hz))
  have hl := hsnd (hsnd (hfst hz))
  have hp := aux_deriv_unique (P := small h c ε a m x b) ε hq hl hn
    (angle_constraint h c ε a x b hg) (moment_constraint h c ε a m x b)
  rw [physical_lift]
  exact ((mix_deriv hq hp hθ).congr_deriv (mix_rates h c ε a m x b)).prodMk (hsnd hz)

end Derivatives


/-! ## First-order expansion with explicit smooth remainders -/

def planar (β h g : ℝ) (z : State) : State :=
  let c₀ := base β z.1.1 z.2
  ((osc h c₀ z.1.1, 0), osc g c₀ z.2)

def shear (h c : ℝ) (q : Pair) : ℝ :=
  h * (1 - c) * (q.1 ^ 2 - q.2 ^ 2) / Coordinates.sq q ^ 2

def action (h c : ℝ) (q : Pair) : ℝ :=
  h * (q.2 ^ 2 + c * q.1 ^ 2)

/-- Its two nonzero components integrate to the two passive observables. -/
def jet (β h : ℝ) (z : State) : State :=
  let c₀ := base β z.1.1 z.2
  ((0, (shear h c₀ z.1.1 * z.1.2.2,
        -action h c₀ z.1.1 * sin z.1.2.1 * cos z.1.2.1)), 0)

/-- A factorization of the auxiliary vector with no division by detuning. -/
def radial (q : Pair) (ℓ : ℝ) : Pair := (ℓ / Coordinates.sq q) • perp q

theorem aux_factor (ε : ℝ) (q : Pair) (ℓ : ℝ) :
    aux ε q ℓ = ε • radial q ℓ := by
  rw [aux, radial, smul_smul, mul_div_assoc]

/-- Quadratic coefficient of the angular speed after subtraction of its
linear jet. The denominator stays separated from zero in the chart. -/
def angleError (h c₀ ε θ ℓ : ℝ) (q : Pair) : ℝ :=
  let r := radial q ℓ
  let c := c₀ + (ε * r.1) ^ 2
  (drift h c θ q (ε • r) + ε * (shear h c₀ q * ℓ * Coordinates.sq r -
    h * r.1 ^ 2 * (q.1 * r.2 + q.2 * r.1))) /
    (Coordinates.sq q - Coordinates.sq (ε • r))

def momentError (h c₀ ε θ : ℝ) (q r : Pair) : ℝ :=
  let w := mix θ q (ε • r)
  (-h) * ((cos θ ^ 2 - sin θ ^ 2) * (q.2 * r.2 + c₀ * q.1 * r.1)
    - ε * sin θ * cos θ * (r.2 ^ 2 + c₀ * r.1 ^ 2)
    + ε * r.1 ^ 2 * w.1.1 * w.2.1)

def largeError (h c₀ ε θ ℓ : ℝ) (q : Pair) : Pair :=
  let r := radial q ℓ
  let c := c₀ + (ε * r.1) ^ 2
  (0, -h * r.1 ^ 2 * q.1) +
    (shear h c₀ q * ℓ + ε * angleError h c₀ ε θ ℓ q) • r +
    sin θ • osc h c (mix θ q (ε • r)).2

def otherError (g δ c₀ ε : ℝ) (y r : Pair) : Pair :=
  (δ * y.2, -(δ * (c₀ + (ε * r.1) ^ 2) + g * r.1 ^ 2) * y.1)

/-- Dependence on the detuning is regular, even for the order-two residual. -/
def remainder (β h g δ ε : ℝ) (z : State) : State :=
  let q := z.1.1
  let θ := z.1.2.1
  let ℓ := z.1.2.2
  let r := radial q ℓ
  let c₀ := base β q z.2
  ((largeError h c₀ ε θ ℓ q,
    (angleError h c₀ ε θ ℓ q, momentError h c₀ ε θ q r)), otherError g δ c₀ ε z.2 r)


private theorem shear_identity (h c ℓ : ℝ) (q : Pair) (hn : Coordinates.sq q ≠ 0) :
    let r := radial q ℓ
    h * (1 - c) * (q.1 * r.2 + q.2 * r.1) =
      shear h c q * ℓ * Coordinates.sq q := by
  simp only [radial, perp, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, shear]
  field_simp
  ring

theorem angle_expand (h c₀ ε θ ℓ : ℝ) (q : Pair) (hn : Coordinates.sq q ≠ 0)
    (hg : Coordinates.sq q - Coordinates.sq (ε • radial q ℓ) ≠ 0) :
    let r := radial q ℓ
    angle h (c₀ + (ε * r.1) ^ 2) ε θ q (ε • r) =
      ε * (shear h c₀ q * ℓ) + ε ^ 2 * angleError h c₀ ε θ ℓ q := by
  have hh := shear_identity h c₀ ℓ q hn
  dsimp only [angle, angleError]
  apply mul_right_cancel₀ hg
  rw [div_mul_cancel₀ _ hg, add_mul, mul_assoc (ε ^ 2), div_mul_cancel₀ _ hg]
  have hs (r : Pair) : Coordinates.sq (ε • r) = ε ^ 2 * Coordinates.sq r := by
    simp only [Coordinates.sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hs]
  simp only [osc, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination ε * hh

theorem moment_expand (h c₀ ε θ : ℝ) (q r : Pair) :
    moment h (c₀ + (ε * r.1) ^ 2) ε θ q (ε • r) =
      ε * (-action h c₀ q * sin θ * cos θ) + ε ^ 2 * momentError h c₀ ε θ q r := by
  simp only [moment, momentError, action, mix, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  ring

theorem large_expand (h c₀ ε θ ℓ : ℝ) (q : Pair) (hn : Coordinates.sq q ≠ 0)
    (hg : Coordinates.sq q - Coordinates.sq (ε • radial q ℓ) ≠ 0) :
    let r := radial q ℓ
    let c := c₀ + (ε * r.1) ^ 2
    large h c ε θ (angle h c ε θ q (ε • r)) q (ε • r) =
      osc h c₀ q + ε ^ 2 • largeError h c₀ ε θ ℓ q := by
  dsimp only [large, largeError]
  rw [angle_expand h c₀ ε θ ℓ q hn hg]
  ext <;> simp only [osc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
      <;> ring

theorem other_expand (g δ c₀ ε : ℝ) (y r : Pair) :
    osc (g + ε ^ 2 * δ) (c₀ + (ε * r.1) ^ 2) y =
      osc g c₀ y + ε ^ 2 • otherError g δ c₀ ε y r := by
  ext <;> simp only [osc, otherError, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add] <;> ring


/-- The derivative in detuning at zero lies entirely in the two slow
coordinates. The perturbation of the unchanged frequency is included. -/
theorem field_expand (β h g δ ε : ℝ) (z : State)
    (hn : Coordinates.sq z.1.1 ≠ 0) (hg : gap ε z ≠ 0) :
    field β h g δ ε z =
      planar β h g z + ε • jet β h z + ε ^ 2 • remainder β h g δ ε z := by
  rw [gap, aux_factor] at hg
  simp only [field, coeff, aux_factor, jet, planar, remainder,
    Prod.smul_fst, smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simpa only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] using
      large_expand h (base β z.1.1 z.2) ε z.1.2.1 z.1.2.2 z.1.1 hn hg
  · simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, zero_add] using
      angle_expand h (base β z.1.1 z.2) ε z.1.2.1 z.1.2.2 z.1.1 hn hg
  · simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.snd_zero, zero_add] using
      moment_expand h (base β z.1.1 z.2) ε z.1.2.1 z.1.1 (radial z.1.1 z.1.2.2)
  · simpa only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero] using
      other_expand g δ (base β z.1.1 z.2) ε z.2 (radial z.1.1 z.1.2.2)


@[simp] theorem gap_zero (z : State) : gap 0 z = Coordinates.sq z.1.1 := by
  simp [gap, aux_factor, Coordinates.sq]

@[simp] theorem field_zero (β h g δ : ℝ) (z : State) :
    field β h g δ 0 z = planar β h g z := by
  simp [field, planar, coeff, aux_factor, angle, moment, large, dot, osc]

/-- Both distinguished planes are invariant for every detuning. -/
theorem field_left_plane (β h g δ ε : ℝ) (q y : Pair) :
    field β h g δ ε ((q, (0, 0)), y) =
      ((osc h (base β q y) q, 0), osc (g + ε ^ 2 * δ) (base β q y) y) := by
  simp [field, coeff, aux, angle, moment, drift, large, dot, mix, osc, Prod.mk_zero_zero]

theorem field_right_plane (β h g δ ε : ℝ) (q y : Pair) :
    field β h g δ ε ((q, (π / 2, 0)), y) =
      ((osc ((1 + ε ^ 2) * h) (base β q y) q, 0), osc (g + ε ^ 2 * δ) (base β q y) y) := by
  ext <;> simp [field, coeff, aux, angle, moment, drift, large, dot, mix, osc]
      <;> ring

def physicalEnergy (β : ℝ) (w : State) : ℝ :=
  let s := w.1.1.1 ^ 2 + w.1.2.1 ^ 2 + w.2.1 ^ 2
  w.1.1.2 ^ 2 + w.1.2.2 ^ 2 + w.2.2 ^ 2 + β * s + s ^ 2 / 2

def planarEnergy (β : ℝ) (q y : Pair) : ℝ :=
  let s := q.1 ^ 2 + y.1 ^ 2
  q.2 ^ 2 + y.2 ^ 2 + β * s + s ^ 2 / 2

def energyError (β ε : ℝ) (z : State) : ℝ :=
  let r := radial z.1.1 z.1.2.2
  r.2 ^ 2 + base β z.1.1 z.2 * r.1 ^ 2 + ε ^ 2 * r.1 ^ 4 / 2

/-- Exact energy correction, including the fourth-order term. -/
theorem energy_expand (β ε : ℝ) (z : State) :
    physicalEnergy β (lift ε z) =
      planarEnergy β z.1.1 z.2 + ε ^ 2 * energyError β ε z := by
  simp only [physicalEnergy, lift, chart, mix_positions, mix_velocities, aux_factor,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, planarEnergy, energyError, base]
  ring


/-! ## Smooth extension at zero detuning -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {n : WithTop ℕ∞} {q r : E → Pair} {β h g δ ε θ ℓ c : E → ℝ} {z : E → State}

private theorem smooth_radial (hq : ContDiffAt ℝ n q x) (hl : ContDiffAt ℝ n ℓ x)
    (hn : Coordinates.sq (q x) ≠ 0) :
    ContDiffAt ℝ n (fun u => radial (q u) (ℓ u)) x :=
  (hl.div ((hq.fst.pow 2).add (hq.snd.pow 2)) hn).smul (hq.snd.neg.prodMk hq.fst)

private theorem smooth_shear (hh : ContDiffAt ℝ n h x) (hc : ContDiffAt ℝ n c x)
    (hq : ContDiffAt ℝ n q x) (hn : Coordinates.sq (q x) ≠ 0) :
    ContDiffAt ℝ n (fun u => shear (h u) (c u) (q u)) x := by
  exact ((hh.mul (contDiffAt_const.sub hc)).mul ((hq.fst.pow 2).sub (hq.snd.pow 2))).div
    (((hq.fst.pow 2).add (hq.snd.pow 2)).pow 2) (pow_ne_zero 2 hn)

private theorem smooth_drift (hh : ContDiffAt ℝ n h x) (hc : ContDiffAt ℝ n c x)
    (ht : ContDiffAt ℝ n θ x) (hq : ContDiffAt ℝ n q x) (hr : ContDiffAt ℝ n r x) :
    ContDiffAt ℝ n (fun u => drift (h u) (c u) (θ u) (q u) (r u)) x := by
  dsimp only [drift, dot, mix, osc]
  fun_prop

private theorem smooth_angleError (hh : ContDiffAt ℝ n h x)
    (hc : ContDiffAt ℝ n c x) (he : ContDiffAt ℝ n ε x) (ht : ContDiffAt ℝ n θ x)
    (hl : ContDiffAt ℝ n ℓ x) (hq : ContDiffAt ℝ n q x)
    (hn : Coordinates.sq (q x) ≠ 0)
    (hg : Coordinates.sq (q x) - Coordinates.sq (ε x • radial (q x) (ℓ x)) ≠ 0) :
    ContDiffAt ℝ n (fun u => angleError (h u) (c u) (ε u) (θ u) (ℓ u) (q u)) x := by
  have hr := smooth_radial hq hl hn
  have hs := smooth_shear hh hc hq hn
  have hd := smooth_drift hh (hc.add ((he.mul hr.fst).pow 2)) ht hq (he.smul hr)
  dsimp only [angleError]
  refine ContDiffAt.div (hd.add (he.mul ?_)) ?_ hg
  · exact (((hs.mul hl).mul ((hr.fst.pow 2).add (hr.snd.pow 2))).sub
      ((hh.mul (hr.fst.pow 2)).mul ((hq.fst.mul hr.snd).add (hq.snd.mul hr.fst))))
  · exact ((hq.fst.pow 2).add (hq.snd.pow 2)).sub
      (((he.smul hr).fst.pow 2).add ((he.smul hr).snd.pow 2))

theorem smooth_gap (he : ContDiffAt ℝ n ε x) (hz : ContDiffAt ℝ n z x)
    (hn : Coordinates.sq (z x).1.1 ≠ 0) :
    ContDiffAt ℝ n (fun u => gap (ε u) (z u)) x := by
  have hq := hz.fst.fst
  have hp := he.smul (smooth_radial hq hz.fst.snd.snd hn)
  simp only [gap, aux_factor]
  exact ((hq.fst.pow 2).add (hq.snd.pow 2)).sub ((hp.fst.pow 2).add (hp.snd.pow 2))

theorem smooth_jet (hb : ContDiffAt ℝ n β x) (hh : ContDiffAt ℝ n h x)
    (hz : ContDiffAt ℝ n z x) (hn : Coordinates.sq (z x).1.1 ≠ 0) :
    ContDiffAt ℝ n (fun u => jet (β u) (h u) (z u)) x := by
  have hc : ContDiffAt ℝ n (fun u => base (β u) (z u).1.1 (z u).2) x := by
    unfold base
    fun_prop
  refine ((contDiffAt_const.prodMk (((smooth_shear hh hc hz.fst.fst hn).mul
    hz.fst.snd.snd).prodMk ?_)).prodMk contDiffAt_const)
  unfold action base
  fun_prop


private theorem smooth_largeError (hh : ContDiffAt ℝ n h x)
    (hc : ContDiffAt ℝ n c x) (he : ContDiffAt ℝ n ε x) (ht : ContDiffAt ℝ n θ x)
    (hl : ContDiffAt ℝ n ℓ x) (hq : ContDiffAt ℝ n q x)
    (hn : Coordinates.sq (q x) ≠ 0)
    (ha : ContDiffAt ℝ n (fun u => angleError (h u) (c u) (ε u) (θ u) (ℓ u) (q u)) x) :
    ContDiffAt ℝ n (fun u => largeError (h u) (c u) (ε u) (θ u) (ℓ u) (q u)) x := by
  have hr := smooth_radial hq hl hn
  have hs := smooth_shear hh hc hq hn
  refine ContDiffAt.add ((contDiffAt_const.prodMk
    ((hh.neg.mul (hr.fst.pow 2)).mul hq.fst)).add
    (((hs.mul hl).add (he.mul ha)).smul hr)) ?_
  dsimp only [osc, mix]
  fun_prop

private theorem smooth_momentError (hh : ContDiffAt ℝ n h x)
    (hc : ContDiffAt ℝ n c x) (he : ContDiffAt ℝ n ε x) (ht : ContDiffAt ℝ n θ x)
    (hq : ContDiffAt ℝ n q x) (hr : ContDiffAt ℝ n r x) :
    ContDiffAt ℝ n (fun u => momentError (h u) (c u) (ε u) (θ u) (q u) (r u)) x := by
  dsimp only [momentError, mix]
  fun_prop

private theorem smooth_otherError (hg : ContDiffAt ℝ n g x) (hd : ContDiffAt ℝ n δ x)
    (hc : ContDiffAt ℝ n c x) (he : ContDiffAt ℝ n ε x) (hq : ContDiffAt ℝ n q x)
    (hr : ContDiffAt ℝ n r x) :
    ContDiffAt ℝ n (fun u => otherError (g u) (δ u) (c u) (ε u) (q u) (r u)) x := by
  unfold otherError
  fun_prop

theorem smooth_remainder (hb : ContDiffAt ℝ n β x) (hh : ContDiffAt ℝ n h x)
    (hg : ContDiffAt ℝ n g x) (hd : ContDiffAt ℝ n δ x)
    (he : ContDiffAt ℝ n ε x) (hz : ContDiffAt ℝ n z x)
    (hn : Coordinates.sq (z x).1.1 ≠ 0) (hw : gap (ε x) (z x) ≠ 0) :
    ContDiffAt ℝ n (fun u => remainder (β u) (h u) (g u) (δ u) (ε u) (z u)) x := by
  rw [gap, aux_factor] at hw
  have hc : ContDiffAt ℝ n (fun u => base (β u) (z u).1.1 (z u).2) x := by
    unfold base
    fun_prop
  have hq := hz.fst.fst
  have ht := hz.fst.snd.fst
  have hl := hz.fst.snd.snd
  have hr := smooth_radial hq hl hn
  have ha := smooth_angleError hh hc he ht hl hq hn hw
  exact ((smooth_largeError hh hc he ht hl hq hn ha).prodMk
    (ha.prodMk (smooth_momentError hh hc he ht hq hr))).prodMk
      (smooth_otherError hg hd hc he hz.snd hr)

theorem smooth_energyError (hb : ContDiffAt ℝ n β x) (he : ContDiffAt ℝ n ε x)
    (hz : ContDiffAt ℝ n z x) (hn : Coordinates.sq (z x).1.1 ≠ 0) :
    ContDiffAt ℝ n (fun u => energyError (β u) (ε u) (z u)) x := by
  have hr := smooth_radial hz.fst.fst hz.fst.snd.snd hn
  have hc : ContDiffAt ℝ n (fun u => base (β u) (z u).1.1 (z u).2) x := by
    unfold base
    fun_prop
  exact ((hr.snd.pow 2).add (hc.mul (hr.fst.pow 2))).add
    (((he.pow 2).mul (hr.fst.pow 4)).div_const 2)


theorem smooth_planar (hb : ContDiffAt ℝ n β x) (hh : ContDiffAt ℝ n h x)
    (hg : ContDiffAt ℝ n g x) (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun u => planar (β u) (h u) (g u) (z u)) x := by
  dsimp only [planar, base, osc]
  fun_prop

/-- Joint smoothness under variation of detuning, frequencies, coefficient
and coordinates. No division by the detuning appears. -/
theorem smooth_field (hb : ContDiffAt ℝ n β x) (hh : ContDiffAt ℝ n h x)
    (hg : ContDiffAt ℝ n g x) (hd : ContDiffAt ℝ n δ x)
    (he : ContDiffAt ℝ n ε x) (hz : ContDiffAt ℝ n z x)
    (hn : Coordinates.sq (z x).1.1 ≠ 0) (hw : gap (ε x) (z x) ≠ 0) :
    ContDiffAt ℝ n (fun u => field (β u) (h u) (g u) (δ u) (ε u) (z u)) x := by
  have hj := smooth_jet hb hh hz hn
  have hr := smooth_remainder hb hh hg hd he hz hn hw
  have hp := smooth_planar hb hh hg hz
  have hs : ContinuousAt (fun u => Coordinates.sq (z u).1.1) x := by
    have hc := hz.continuousAt
    unfold Coordinates.sq
    fun_prop
  apply ((hp.add (he.smul hj)).add ((he.pow 2).smul hr)).congr_of_eventuallyEq
  filter_upwards [hs.eventually_ne hn, (smooth_gap he hz hn).continuousAt.eventually_ne hw]
    with u hu hu'
  exact field_expand _ _ _ _ _ _ hu hu'

end Smooth

theorem field_at_zero (β h g δ : ℝ) {z : State} (hn : Coordinates.sq z.1.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × State => field β h g δ p.1 p.2) (0, z) :=
  smooth_field contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
    contDiffAt_fst contDiffAt_snd hn (by simpa using hn)

/-- The exact first variation with respect to detuning. -/
theorem field_deriv (β h g δ : ℝ) {z : State} (hn : Coordinates.sq z.1.1 ≠ 0) :
    HasDerivAt (fun ε => field β h g δ ε z) (jet β h z) 0 := by
  have h0 : gap 0 z ≠ 0 := by simpa using hn
  have hr : ContDiffAt ℝ 1 (fun ε => remainder β h g δ ε z) 0 :=
    smooth_remainder contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_id contDiffAt_const hn h0
  have hw : ContDiffAt ℝ 1 (fun ε => gap ε z) 0 :=
    smooth_gap contDiffAt_id contDiffAt_const hn
  have hd := hasDerivAt_id' (0 : ℝ)
  have hD := ((hasDerivAt_const 0 (planar β h g z)).add
    (hd.smul (hasDerivAt_const 0 (jet β h z)))).add
      ((hd.pow 2).smul (hr.differentiableAt one_ne_zero).hasDerivAt)
  apply (hD.congr_deriv (by norm_num)).congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually_ne h0] with ε he
  exact field_expand _ _ _ _ _ _ hn he


/-! ## Uniform derivative bounds on compact sets -/

section Compact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NontrivialTopology X]
    {U : Set (ℝ × X)} {K : Set X}

/-- Restricting a joint derivative to the phase variables does not increase
its operator norm, with the product equipped with the maximum norm. -/
theorem norm_iterated_slice (m : ℕ) (hU : IsOpen U) {F : ℝ × X → Y}
    (hF : ∀ p ∈ U, ContDiffAt ℝ ∞ F p) {ε : ℝ} {x : X} (hx : (ε, x) ∈ U) :
    ‖iteratedFDeriv ℝ m (fun y => F (ε, y)) x‖ ≤ ‖iteratedFDeriv ℝ m F (ε, x)‖ := by
  let i := ContinuousLinearMap.inr ℝ ℝ X
  let a : ℝ × X := (ε, 0)
  let G := fun p => F (a + p)
  let V := (fun p => a + p) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hV' : IsOpen (i ⁻¹' V) := hV.preimage i.continuous
  have hi (y : X) : a + i y = (ε, y) := by simp [a, i, Prod.mk_add_mk]
  have hv : i x ∈ V := show a + i x ∈ U by rw [hi]; exact hx
  have hg : ContDiffOn ℝ ∞ G V := by
    intro p hp
    have ht : ContDiffAt ℝ ∞ (fun q => a + q) p := by fun_prop
    exact ((hF (a + p) hp).comp p ht).contDiffWithinAt
  have heq := i.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn hV'.uniqueDiffOn
    hv (i := m) (by simp)
  rw [iteratedFDerivWithin_of_isOpen m hV' (show x ∈ i ⁻¹' V from hv),
      iteratedFDerivWithin_of_isOpen m hV hv] at heq
  have hprod : G ∘ i = fun y => F (ε, y) := by
    funext y
    exact congrArg F (hi y)
  rw [hprod] at heq
  dsimp only [G] at heq
  rw [iteratedFDeriv_comp_add_left, hi] at heq
  rw [heq]
  have hb := (iteratedFDeriv ℝ m F (ε, x)).norm_compContinuousLinearMap_le (fun _ => i)
  simpa [i, ContinuousLinearMap.norm_inr] using hb

omit [NontrivialTopology X] [NormedSpace ℝ X] in
theorem compact_tube (hK : IsCompact K) (hU : IsOpen U) (h0 : ∀ x ∈ K, (0, x) ∈ U) :
    ∃ ρ > (0 : ℝ), Icc (-ρ) ρ ×ˢ K ⊆ U := by
  have hsub : {(0 : ℝ)} ×ˢ K ⊆ U := by
    rintro ⟨e, x⟩ ⟨he, hx⟩
    change e = 0 at he
    exact he.symm ▸ h0 x hx
  obtain ⟨W, V, hw, _, hW, hV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (Set.mem_singleton (0 : ℝ))))
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hc := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hc
  exact (Set.prod_mono hc hV).trans hWV


/-- A smooth exact factorization on an open chart gives a uniform quadratic
bound for every fixed finite order of phase derivatives. -/
theorem quadratic_estimate (m : ℕ) (hK : IsCompact K) (hU : IsOpen U)
    (h0 : ∀ x ∈ K, (0, x) ∈ U) {F R : ℝ → X → Y}
    (hR : ∀ p ∈ U, ContDiffAt ℝ ∞ (Function.uncurry R) p)
    (heq : ∀ ε x, (ε, x) ∈ U → F ε x = ε ^ 2 • R ε x) :
    ∃ ρ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ρ → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (F ε) x‖ ≤ M * ε ^ 2 := by
  obtain ⟨ρ, hρ, hρU⟩ := compact_tube hK hU h0
  have hc : ContinuousOn (iteratedFDeriv ℝ m (Function.uncurry R)) (Icc (-ρ) ρ ×ˢ K) :=
    fun p hp => ((hR p (hρU hp)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨ρ, hρ, max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro ε he x hx
  have hp : (ε, x) ∈ Icc (-ρ) ρ ×ˢ K := ⟨abs_le.mp he, hx⟩
  have hw : (ε, x) ∈ U := hρU hp
  have ht : ContDiffAt ℝ ∞ (fun y => (ε, y)) x := by fun_prop
  have hr : ContDiffAt ℝ m (R ε) x :=
    ((hR (ε, x) hw).comp x ht).of_le (by simp)
  have hevent : F ε =ᶠ[𝓝 x] (fun y => ε ^ 2 • R ε y) := by
    filter_upwards [ht.continuousAt.preimage_mem_nhds (hU.mem_nhds hw)] with y hy
    exact heq ε y hy
  rw [(hevent.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_smul_apply' hr,
      norm_smul, Real.norm_of_nonneg (_root_.sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((norm_iterated_slice m hU hR hw).trans ((hC (ε, x) hp).trans (le_max_right _ _)))
    (_root_.sq_nonneg _)

end Compact


/-- Open branch of the rotating chart on which the large axis is longer. -/
def valid : Set (ℝ × State) :=
  {p | 0 < Coordinates.sq p.2.1.1 ∧ 0 < gap p.1 p.2}

theorem isOpen_valid : IsOpen valid := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hq : ContinuousAt (fun w : ℝ × State => Coordinates.sq w.2.1.1) p := by
    unfold Coordinates.sq
    fun_prop
  have hg : ContDiffAt ℝ ∞ (fun w : ℝ × State => gap w.1 w.2) p :=
    smooth_gap contDiffAt_fst contDiffAt_snd hp.1.ne'
  exact (hq.eventually (lt_mem_nhds hp.1)).and (hg.continuousAt.eventually (lt_mem_nhds hp.2))

theorem valid_zero {z : State} (hn : Coordinates.sq z.1.1 ≠ 0) : (0, z) ∈ valid := by
  have h0 := lt_of_le_of_ne (Coordinates.sq_nonneg z.1.1) (Ne.symm hn)
  exact ⟨h0, by simpa using h0⟩

/-- One detuning interval works throughout a compact family of arcs. -/
theorem uniform_gap {K : Set State} (hK : IsCompact K)
    (hn : ∀ z ∈ K, Coordinates.sq z.1.1 ≠ 0) :
    ∃ ρ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ρ → ∀ z ∈ K, 0 < gap ε z := by
  obtain ⟨ρ, hρ, hi⟩ := compact_tube hK isOpen_valid (fun x hx => valid_zero (hn x hx))
  exact ⟨ρ, hρ, fun ε he z hz => (hi (a := (ε, z)) ⟨abs_le.mp he, hz⟩).2⟩


/-- Uniform Cᵐ order-two estimate, including the angular and momentum
coordinates and the perturbation of the unchanged oscillator. -/
theorem field_quadratic (β h g δ : ℝ) (m : ℕ) {K : Set State} (hK : IsCompact K)
    (hn : ∀ z ∈ K, Coordinates.sq z.1.1 ≠ 0) :
    ∃ ρ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ρ → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m
        (fun w => field β h g δ ε w - (planar β h g w + ε • jet β h w)) z‖ ≤ M * ε ^ 2 := by
  refine quadratic_estimate m hK isOpen_valid (fun z hz => valid_zero (hn z hz))
    (R := remainder β h g δ) ?_ ?_
  · intro p hp
    exact smooth_remainder contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_fst contDiffAt_snd hp.1.ne' hp.2.ne'
  · intro ε z hz
    rw [field_expand β h g δ ε z hz.1.ne' hz.2.ne', add_sub_cancel_left]

theorem energy_quadratic (β : ℝ) (m : ℕ) {K : Set State} (hK : IsCompact K)
    (hn : ∀ z ∈ K, Coordinates.sq z.1.1 ≠ 0) :
    ∃ ρ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ρ → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m
        (fun w : State => physicalEnergy β (lift ε w) - planarEnergy β w.1.1 w.2) z‖ ≤ M * ε ^ 2 := by
  refine quadratic_estimate m hK isOpen_valid (fun z hz => valid_zero (hn z hz))
    (R := energyError β) ?_ ?_
  · intro p hp
    exact smooth_energyError contDiffAt_const contDiffAt_fst contDiffAt_snd hp.1.ne'
  · intro ε z _
    rw [energy_expand, add_sub_cancel_left, smul_eq_mul]

end Kirchhoff.Slow.Rotation
