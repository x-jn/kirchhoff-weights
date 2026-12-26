module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Damped and reduced passive oscillators

Here `ρ` is the rescaled frequency, `d` the rescaled damping coefficient.
Both use the physical time unit 1/λ. The within-set derivatives include
both ends of a closed arc.
-/

noncomputable section
namespace Damping.Transfer

/-- The physical pair at a point of an arc, in rescaled time. -/
def DampedAt (I : Set ℝ) (ρ d : ℝ) (c x v : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt x (ρ * v t) I t ∧
  HasDerivWithinAt v (-ρ * c t * x t - 2 * d * v t) I t

/-- The pair obtained by removing the scalar exponential. -/
def ReducedAt (I : Set ℝ) (ρ d : ℝ) (c x v : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt x (ρ * v t + d * x t) I t ∧
  HasDerivWithinAt v (-ρ * c t * x t - d * v t) I t

variable {I : Set ℝ} {ρ d k t a b : ℝ} {c x v z w : ℝ → ℝ}

theorem DampedAt.reduce (h : DampedAt I ρ d c x v t) :
    ReducedAt I ρ d c (fun s => Real.exp (d * s) * x s)
      (fun s => Real.exp (d * s) * v s) t := by
  have he : HasDerivWithinAt (fun s => Real.exp (d * s)) (Real.exp (d * t) * d) I t := by
    simpa using ((hasDerivWithinAt_id (s := I) (x := t)).const_mul d).exp
  constructor
  · convert he.mul h.1 using 1; ring
  · convert he.mul h.2 using 1; ring

theorem ReducedAt.restore (h : ReducedAt I ρ d c x v t) :
    DampedAt I ρ d c (fun s => Real.exp (-d * s) * x s)
      (fun s => Real.exp (-d * s) * v s) t := by
  have he : HasDerivWithinAt (fun s => Real.exp (-d * s)) (Real.exp (-d * t) * (-d)) I t := by
    simpa using ((hasDerivWithinAt_id (s := I) (x := t)).const_mul (-d)).exp
  constructor
  · convert he.mul h.1 using 1; ring
  · convert he.mul h.2 using 1; ring

/-- Trace zero for the reduced system, expressed on two solution columns. -/
theorem ReducedAt.wronskian (h : ReducedAt I ρ d c x v t) (g : ReducedAt I ρ d c z w t) :
    HasDerivWithinAt (fun s => x s * w s - z s * v s) 0 I t := by
  convert (h.1.mul g.2).sub (g.1.mul h.2) using 1; ring

/-- Unit determinant for the transfer of the reduced system. -/
theorem reduced_wronskian (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I)
    (h : ∀ s ∈ I, ReducedAt I ρ d c x v s) (g : ∀ s ∈ I, ReducedAt I ρ d c z w s) :
    x b * w b - z b * v b = x a * w a - z a * v a := by
  have hW := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => x s * w s - z s * v s) (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun s hs => (h s hs).wronskian (g s hs)) (by simp) ha hb
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hW

/-- Physical transfers acquire exactly the factor exp(−2d(b−a)) in their determinant. -/
theorem damped_wronskian (hI : Convex ℝ I) (ha : a ∈ I) (hb : b ∈ I)
    (h : ∀ s ∈ I, DampedAt I ρ d c x v s) (g : ∀ s ∈ I, DampedAt I ρ d c z w s) :
    x b * w b - z b * v b =
    Real.exp (-2 * d * (b-a)) * (x a * w a - z a * v a) := by
  have hw := reduced_wronskian hI ha hb
    (fun s hs => (h s hs).reduce) (fun s hs => (g s hs).reduce)
  apply mul_left_cancel₀ (show Real.exp (d * b) * Real.exp (d * b) ≠ 0 by positivity)
  rw [← mul_assoc (Real.exp _ * _) (Real.exp _) _, ← Real.exp_add, ← Real.exp_add,
    show d*b + d*b + -2*d*(b-a) = d*a+d*a by ring, Real.exp_add, Real.exp_add]
  linear_combination hw

/-- The shear removes the two diagonal terms from the trace-free system. -/
theorem ReducedAt.shear (h : ReducedAt I ρ d c x v t) (hd : d = ρ * k) :
    HasDerivWithinAt x (ρ * (v t + k * x t)) I t ∧
    HasDerivWithinAt (fun s => v s + k * x s) (-ρ * (c t - k^2) * x t) I t := by
  subst d
  constructor
  · convert h.1 using 1; ring
  · convert h.2.add (h.1.const_mul k) using 1; ring

/-- Both identities of eq:form, with k=d/ρ represented by d=ρk. -/
theorem ReducedAt.forms (h : ReducedAt I ρ d c x v t) (hd : d = ρ * k)
    {c₁ : ℝ} (hc : HasDerivWithinAt c c₁ I t) :
    HasDerivWithinAt (fun s => c s * x s^2 + 2*k*x s*v s + v s^2)
      (c₁ * x t^2) I t ∧
    HasDerivWithinAt (fun s => x s*v s + k*x s^2)
      (ρ * (v t^2 + 2*k*x t*v t + 2*k^2*x t^2 - c t*x t^2)) I t := by
  subst d
  constructor
  · convert ((hc.mul (h.1.pow 2)).add ((h.1.const_mul (2*k)).mul h.2)).add
      (h.2.pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  · convert (h.1.mul h.2).add ((h.1.pow 2).const_mul k) using 1
    ring

end Damping.Transfer
