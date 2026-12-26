module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar comparison and modal energy identities

An upper supporting function suffices at each time. In particular, when the
coefficient is controlled by a differentiable increasing path, the coefficient
itself need not be differentiable at any prescribed time. The real inner
product covers both real fibres and complex fibres viewed as real spaces.
-/

noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Damping.Modal

variable {a b : ℝ}

/-- Integrating-factor comparison with differentiable upper supports on the right. -/
theorem growth_of_upper_support {f p p' : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hp' : ∀ t ∈ Ico a b, HasDerivWithinAt p (p' t) (Ici t) t)
    (hs : ∀ t ∈ Ico a b, ∃ (g : ℝ → ℝ) (d : ℝ),
      g t = f t ∧ (∀ s ∈ Icc t b, f s ≤ g s) ∧
      HasDerivWithinAt g d (Ici t) t ∧ d ≤ p' t * f t) :
    f b ≤ f a * Real.exp (p b - p a) := by
  let F := fun s => f s * Real.exp (-p s)
  have hF : ContinuousOn F (Icc a b) := hf.mul hp.neg.rexp
  have hmono : F b ≤ F a := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => F a)
      (B' := fun _ => 0) hF le_rfl continuousOn_const
      (fun t _ => hasDerivWithinAt_const t (Ici t) (F a)) _ (right_mem_Icc.mpr hab)
    intro t ht r hr
    obtain ⟨g, d, hgt, hge, hgd, hd⟩ := hs t ht
    have hderiv := hgd.mul (hp' t ht).neg.exp
    have hsign : d * Real.exp (-p t) + g t * (Real.exp (-p t) * -p' t) ≤ 0 := by
      rw [hgt]
      linarith only [mul_le_mul_of_nonneg_right hd (Real.exp_pos (-p t)).le]
    have hsl := hderiv.liminf_right_slope_le (lt_of_le_of_lt hsign hr)
    refine (hsl.and_eventually (Ioc_mem_nhdsGT ht.2)).mono ?_
    intro s hs
    rcases hs with ⟨hslope, hst, hsb⟩
    apply lt_of_le_of_lt _ hslope
    rw [slope_def_field, slope_def_field]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hst.le)
    simp only [F, Pi.mul_apply, hgt]
    exact sub_le_sub (mul_le_mul_of_nonneg_right (hge s ⟨hst.le, hsb⟩) (Real.exp_pos _).le) le_rfl
  have hmul := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (p b)).le
  simp only [F, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  rwa [sub_eq_neg_add]

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared modal energy in displacement-frequency and velocity coordinates. -/
def energy (c : ℝ) (x v : E) : ℝ := ‖v‖ ^ 2 + c * ‖x‖ ^ 2

theorem energy_nonneg {c : ℝ} (hc : 0 ≤ c) (x v : E) : 0 ≤ energy c x v := by
  unfold energy
  positivity

theorem energy_ge {μ c : ℝ} (hc : μ ≤ c) (x v : E) :
    μ * ‖x‖ ^ 2 ≤ energy c x v :=
  le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)) (le_add_of_nonneg_left (sq_nonneg _))

variable {x v : ℝ → E} {c : ℝ → ℝ} {ω γ t u : ℝ}

theorem continuousOn_energy (hc : ContinuousOn c (Icc a b))
    (hx : ContinuousOn x (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun s => energy (c s) (x s) (v s)) (Icc a b) :=
  (hv.norm.pow 2).add (hc.mul (hx.norm.pow 2))

variable [InnerProductSpace ℝ E]

/-- Forced energy identity, also valid at a one-sided endpoint. -/
theorem hasDerivWithinAt_energy_forced {F : E}
    (hc : HasDerivWithinAt c u (Ici t) t)
    (hx : HasDerivWithinAt x (ω • v t) (Ici t) t)
    (hv : HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t + F) (Ici t) t) :
    HasDerivWithinAt (fun s => energy (c s) (x s) (v s))
      (u * ‖x t‖ ^ 2 - 4 * γ * ‖v t‖ ^ 2 + 2 * ⟪v t, F⟫) (Ici t) t := by
  convert hv.norm_sq.add (hc.mul hx.norm_sq) using 1
  · rfl
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_comm (x t) (v t)]
  ring

/-- Equation `eq:eprime` at any time where the coefficient has a right derivative. -/
theorem hasDerivWithinAt_energy (hc : HasDerivWithinAt c u (Ici t) t)
    (hx : HasDerivWithinAt x (ω • v t) (Ici t) t)
    (hv : HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t) :
    HasDerivWithinAt (fun s => energy (c s) (x s) (v s))
      (u * ‖x t‖ ^ 2 - 4 * γ * ‖v t‖ ^ 2) (Ici t) t := by
  simpa using hasDerivWithinAt_energy_forced (F := 0) (γ := γ) hc hx (by simpa using hv)

/-- The cross identity before division by frequency. -/
theorem hasDerivWithinAt_cross
    (hx : HasDerivWithinAt x (ω • v t) (Ici t) t)
    (hv : HasDerivWithinAt v ((-(ω * c t)) • x t - (2 * γ) • v t) (Ici t) t) :
    HasDerivWithinAt (fun s => ⟪x s, v s⟫)
      (ω * ‖v t‖ ^ 2 - ω * c t * ‖x t‖ ^ 2 - 2 * γ * ⟪x t, v t⟫) (Ici t) t := by
  convert hx.inner ℝ hv using 1
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

end Damping.Modal
