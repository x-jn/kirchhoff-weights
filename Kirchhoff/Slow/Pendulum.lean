module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Limiting pendulum and finite switching

We use the variables `u = θ - π/2`, `s = -ℓ` and write `D = α K²`. A
nonlinear quarter arc can be parametrized by the phase of the ellipse in
the coordinates `(sin u, s)`. The time change is strictly increasing even
at a turning point. Thus the times used for matching are genuine flow
times, and we do not need to differentiate a turning time.
-/

open Real Set Filter Topology

noncomputable section

namespace Kirchhoff.Slow.Pendulum

/-- The vector field in translated coordinates. -/
def field (α K : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (α * z.2, -(α * K ^ 2) * sin z.1 * cos z.1)

/-- A real solution on the whole slow time axis. -/
def Solves (α K : ℝ) (u s : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt u (α * s t) t ∧
    HasDerivAt s (-(α * K ^ 2) * sin (u t) * cos (u t)) t

/-- Translation from the full-word increment in the original coordinates. -/
theorem solves_of_word {C D K : ℝ} {θ ℓ : ℝ → ℝ}
    (hDK : D = (-C) * K ^ 2)
    (h : ∀ t, HasDerivAt θ (C * ℓ t) t ∧
      HasDerivAt ℓ (-D * sin (θ t) * cos (θ t)) t) :
    Solves (-C) K (fun t => θ t - π / 2) (fun t => -ℓ t) := by
  intro t
  constructor
  · simpa using (h t).1.sub_const (π / 2)
  · convert (h t).2.neg using 1
    rw [sin_sub_pi_div_two, cos_sub_pi_div_two, hDK]
    ring

/-- Conserved quantity, normalized by the positive factor α/2. -/
def energy (K u s : ℝ) : ℝ := s ^ 2 + K ^ 2 * sin u ^ 2

theorem Solves.energy_deriv {α K : ℝ} {u s : ℝ → ℝ} (h : Solves α K u s) (t : ℝ) :
    HasDerivAt (fun r => energy K (u r) (s r)) 0 t := by
  unfold energy
  have h' := ((h t).2.pow 2).add ((((h t).1.sin).pow 2).const_mul (K ^ 2))
  convert h' using 1
  norm_num
  ring

theorem Solves.energy_eq {α K : ℝ} {u s : ℝ → ℝ} (h : Solves α K u s) (a b : ℝ) :
    energy K (u a) (s a) = energy K (u b) (s b) :=
  is_const_of_deriv_eq_zero (f := fun r => energy K (u r) (s r))
    (fun t => (h.energy_deriv t).differentiableAt) (fun t => (h.energy_deriv t).deriv) a b

/-! ## The unstable arc from the left saddle -/

/-- Position of the increasing separatrix, normalized at its crossing. -/
def sep (α K t : ℝ) : ℝ := 2 * arctan (exp (α * K * t)) - π / 2

theorem sep_zero (α K : ℝ) : sep α K 0 = 0 := by
  simp only [sep, mul_zero, exp_zero, arctan_one]
  ring

theorem sep_deriv (α K t : ℝ) :
    HasDerivAt (sep α K) (α * (K * cos (sep α K t))) t := by
  have h := ((hasDerivAt_id' t).const_mul (α * K)).exp
  have h' := (((hasDerivAt_arctan _).comp t h).const_mul 2).sub_const (π / 2)
  convert h' using 1
  · rfl
  unfold sep
  rw [cos_sub_pi_div_two, sin_two_mul, sin_arctan, cos_arctan]
  have hpos : 0 < 1 + exp (α * K * t) ^ 2 := by positivity
  rw [mul_assoc 2, div_mul_div_comm, Real.mul_self_sqrt hpos.le]
  ring

theorem sep_solves (α K : ℝ) :
    Solves α K (sep α K) (fun t => K * cos (sep α K t)) := by
  intro t
  refine ⟨sep_deriv α K t, ?_⟩
  convert (sep_deriv α K t).cos.const_mul K using 1
  ring

theorem sep_limit {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    Tendsto (fun t => (sep α K t, K * cos (sep α K t))) atBot (𝓝 (-(π / 2), 0)) := by
  have he : Tendsto (fun t : ℝ => exp (α * K * t)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (mul_pos hα hK)).mpr tendsto_id)
  have hu : Tendsto (sep α K) atBot (𝓝 (-(π / 2))) := by
    unfold sep
    simpa [Function.comp_def] using
      (((continuous_arctan.tendsto 0).comp he).const_mul 2).sub_const (π / 2)
  exact hu.prodMk_nhds (by simpa using ((continuous_cos.tendsto _).comp hu).const_mul K)

theorem sep_energy (α K t : ℝ) :
    energy K (sep α K t) (K * cos (sep α K t)) = K ^ 2 := by
  rw [(sep_solves α K).energy_eq t 0]
  simp [sep_zero, energy]


/-! ## A phase parametrization of every subcritical arc -/

/-- Positive bounded angular speed gives a global increasing time change.
The real line is used throughout, so the change has no singularities at
the switching points. -/
theorem phase_clock {ω : ℝ → ℝ} {M : ℝ} (hc : Continuous ω)
    (hp : ∀ x, 0 < ω x) (hb : ∀ x, ω x ≤ M) :
    ∃ T : ℝ ≃o ℝ, T 0 = 0 ∧
      (∀ x, HasDerivAt T (ω x)⁻¹ x) ∧
      (∀ t, HasDerivAt T.symm (ω (T.symm t)) t) := by
  let F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, (ω y)⁻¹
  have hi : Continuous (fun y => (ω y)⁻¹) := hc.inv₀ fun x => (hp x).ne'
  have hF : ∀ x, HasDerivAt F (ω x)⁻¹ x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 x)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  have hm : StrictMono F := strictMono_of_hasDerivAt_pos hF fun x => inv_pos.mpr (hp x)
  have hz : F 0 = 0 := by simp [F]
  have hd : Differentiable ℝ F := fun x => (hF x).differentiableAt
  have hl : ∀ x, M⁻¹ ≤ deriv F x := fun x => by
    rw [(hF x).deriv]
    exact inv_anti₀ (hp x) (hb x)
  have hs : Function.Surjective F := by
    intro y
    have hM := (hp 0).trans_le (hb 0)
    have ha : 0 ≤ M * |y| := mul_nonneg hM.le (abs_nonneg _)
    have hh := mul_sub_le_image_sub_of_le_deriv hd hl ha
    have ll := mul_sub_le_image_sub_of_le_deriv hd hl (neg_nonpos.mpr ha)
    rw [hz, sub_zero, inv_mul_cancel_left₀ hM.ne'] at hh
    rw [hz, zero_sub, neg_neg, inv_mul_cancel_left₀ hM.ne'] at ll
    have hy : y ∈ Icc (F (-(M * |y|))) (F (M * |y|)) :=
      ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc (neg_le_self ha) hd.continuous.continuousOn hy
    exact ⟨x, hx⟩
  let T := StrictMono.orderIsoOfSurjective F hm hs
  refine ⟨T, hz, hF, fun t => ?_⟩
  have hleft : ∀ᶠ y in 𝓝 t, F (T.symm y) = y :=
    Eventually.of_forall fun y => T.apply_symm_apply y
  have hd' := HasDerivAt.of_local_left_inverse T.symm.continuous.continuousAt
    (hF (T.symm t)) (inv_ne_zero (hp _).ne') hleft
  rwa [inv_inv] at hd'

/-- Points on the ellipse with signed ratio r. -/
def ellipse (K r φ : ℝ) : ℝ × ℝ :=
  (arcsin (r * sin φ), K * r * cos φ)

theorem phase_bound {r : ℝ} (hr : |r| < 1) (φ : ℝ) :
    |r * sin φ| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg r) (abs_sin_le_one φ)).trans_lt hr

theorem phase_cos_pos {r : ℝ} (hr : |r| < 1) (φ : ℝ) :
    0 < cos (arcsin (r * sin φ)) := by
  rw [cos_arcsin, Real.sqrt_pos, sub_pos]
  exact (sq_lt_one_iff_abs_lt_one _).mpr (phase_bound hr φ)

theorem ellipse_energy {r : ℝ} (hr : |r| < 1) (K φ : ℝ) :
    energy K (ellipse K r φ).1 (ellipse K r φ).2 = (K * r) ^ 2 := by
  have h := abs_lt.mp (phase_bound hr φ)
  simp only [energy, ellipse, sin_arcsin h.1.le h.2.le]
  linear_combination K ^ 2 * r ^ 2 * sin_sq_add_cos_sq φ

/-- Parametrization by phase yields genuine solutions for all times. -/
theorem ellipse_solves {α K r : ℝ} (hα : 0 < α) (hK : 0 < K) (hr : |r| < 1) :
    ∃ T : ℝ ≃o ℝ, T 0 = 0 ∧
      (∀ φ, HasDerivAt T (α * K * cos (arcsin (r * sin φ)))⁻¹ φ) ∧
      Solves α K (fun t => (ellipse K r (T.symm t)).1)
        (fun t => (ellipse K r (T.symm t)).2) := by
  let ω := fun φ => α * K * cos (arcsin (r * sin φ))
  have hω : Continuous ω := by unfold ω; fun_prop
  have hp : ∀ φ, 0 < ω φ := fun φ => mul_pos (mul_pos hα hK) (phase_cos_pos hr φ)
  have hb : ∀ φ, ω φ ≤ α * K := fun φ =>
    mul_le_of_le_one_right (mul_pos hα hK).le (cos_le_one _)
  obtain ⟨T, hz, hT, ht⟩ := phase_clock hω hp hb
  refine ⟨T, hz, hT, fun t => ?_⟩
  have h := abs_lt.mp (phase_bound hr (T.symm t))
  constructor
  · have h' := (hasDerivAt_arcsin h.1.ne' h.2.ne).comp_of_eq t ((ht t).sin.const_mul r) rfl
    convert h' using 1
    · rfl
    simp only [ellipse, ω, ← cos_arcsin]
    have hpos := phase_cos_pos hr (T.symm t)
    field_simp
  · convert (ht t).cos.const_mul (K * r) using 1
    · rfl
    simp only [ellipse, ω, sin_arcsin h.1.le h.2.le]
    ring


/-! ## Uniqueness and transport at fixed times -/

/-- A scalar, two-sided version of the basic differential inequality
used for both trajectories and their first variations. -/
private theorem zero_both_sides {f g : ℝ → ℝ} {M t₀ : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hn : ∀ t, 0 ≤ f t)
    (hb : ∀ t, |g t| ≤ M * f t) (hz : f t₀ = 0) : ∀ t, f t = 0 := by
  have aux (a : ℝ) (t : ℝ) :
      HasDerivAt (fun x => f x * exp (a * x)) ((g t + a * f t) * exp (a * t)) t := by
    convert (hd t).mul ((hasDerivAt_id' t).const_mul a).exp using 1
    ring
  intro t
  apply le_antisymm _ (hn t)
  rcases le_total t t₀ with ht | ht
  · have hm := monotone_of_hasDerivAt_nonneg (aux M) (fun x =>
      mul_nonneg (by linarith [(abs_le.mp (hb x)).1]) (exp_pos _).le)
    have h := hm ht
    simp only [hz, zero_mul] at h
    exact nonpos_of_mul_nonpos_left h (exp_pos _)
  · have hm := antitone_of_hasDerivAt_nonpos (aux (-M)) (fun x =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hb x)).2]) (exp_pos _).le)
    have h := hm ht
    simp only [hz, zero_mul] at h
    exact nonpos_of_mul_nonpos_left h (exp_pos _)

/-- A second-order system with acceleration controlled by displacement
cannot leave the zero state in either direction. -/
private theorem unique_zero {α B t₀ : ℝ} {u s a : ℝ → ℝ}
    (hb : 0 ≤ B) (hu : ∀ t, HasDerivAt u (α * s t) t)
    (hs : ∀ t, HasDerivAt s (a t) t) (ha : ∀ t, |a t| ≤ B * |u t|)
    (hz : u t₀ = 0 ∧ s t₀ = 0) : ∀ t, u t = 0 ∧ s t = 0 := by
  let E := fun t => u t ^ 2 + s t ^ 2
  let g := fun t => 2 * u t * (α * s t) + 2 * s t * a t
  have hd : ∀ t, HasDerivAt E (g t) t := by
    intro t
    simpa [E, g] using! ((hu t).pow 2).add ((hs t).pow 2)
  have hbound (t : ℝ) : |g t| ≤ (|α| + B) * E t := by
    have hy : 2 * |u t| * |s t| ≤ E t := by
      unfold E
      nlinarith [sq_nonneg (|u t| - |s t|), sq_abs (u t), sq_abs (s t)]
    calc
      |g t| ≤ |2 * u t * (α * s t)| + |2 * s t * a t| := abs_add_le _ _
      _ = 2 * |u t| * (|α| * |s t|) + 2 * |s t| * |a t| := by
        simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ 2 * |u t| * (|α| * |s t|) + 2 * |s t| * (B * |u t|) := by
        gcongr
        exact ha t
      _ = (|α| + B) * (2 * |u t| * |s t|) := by ring
      _ ≤ (|α| + B) * E t := mul_le_mul_of_nonneg_left hy (add_nonneg (abs_nonneg _) hb)
  have hn : ∀ t, 0 ≤ E t := fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz' : E t₀ = 0 := sq_add_sq_eq_zero.mpr hz
  exact fun t => sq_add_sq_eq_zero.mp (zero_both_sides hd hn hbound hz' t)

/-- The Lipschitz constant of the nonlinearity is one. -/
theorem sin_cos_lipschitz (x y : ℝ) :
    |sin x * cos x - sin y * cos y| ≤ |x - y| := by
  have h := abs_sin_sub_sin_le (2 * x) (2 * y)
  rw [sin_two_mul, sin_two_mul, mul_assoc, mul_assoc 2 (sin y), ← mul_sub, ← mul_sub,
    abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
  exact (mul_le_mul_iff_right₀ two_pos).mp h

theorem Solves.unique {α K t₀ : ℝ} {u s v w : ℝ → ℝ}
    (h : Solves α K u s) (h' : Solves α K v w)
    (hu : u t₀ = v t₀) (hs : s t₀ = w t₀) (t : ℝ) : u t = v t ∧ s t = w t := by
  let a := fun t => -(α * K ^ 2) * (sin (u t) * cos (u t) - sin (v t) * cos (v t))
  have h₁ (r : ℝ) : HasDerivAt (fun x => u x - v x) (α * (s r - w r)) r := by
    rw [mul_sub]
    exact (h r).1.sub (h' r).1
  have h₂ (r : ℝ) : HasDerivAt (fun x => s x - w x) (a r) r := by
    unfold a
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    exact (h r).2.sub (h' r).2
  have hb (r : ℝ) : |a r| ≤ |α * K ^ 2| * |u r - v r| := by
    unfold a
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (sin_cos_lipschitz _ _) (abs_nonneg _)
  have ht := unique_zero (abs_nonneg _) h₁ h₂ hb
    ⟨sub_eq_zero.mpr hu, sub_eq_zero.mpr hs⟩ t
  exact ⟨sub_eq_zero.mp ht.1, sub_eq_zero.mp ht.2⟩


/-- The first variation along a fixed trajectory. -/
def Variation (α K : ℝ) (u U S : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt U (α * S t) t ∧
    HasDerivAt S (-(α * K ^ 2) * (cos (u t) ^ 2 - sin (u t) ^ 2) * U t) t

/-- The autonomous field itself transports the unstable tangent. -/
theorem Solves.field_variation {α K : ℝ} {u s : ℝ → ℝ} (h : Solves α K u s) (c : ℝ) :
    Variation α K u (fun t => c * (field α K (u t, s t)).1)
      (fun t => c * (field α K (u t, s t)).2) := by
  intro t
  simp only [field]
  constructor
  · convert ((h t).2.const_mul α).const_mul c using 1
    ring
  · convert ((((h t).1.sin.const_mul (-(α * K ^ 2))).mul (h t).1.cos).const_mul c) using 1
    ring

theorem Variation.unique {α K t₀ : ℝ} {u U S V W : ℝ → ℝ}
    (h : Variation α K u U S) (h' : Variation α K u V W)
    (hu : U t₀ = V t₀) (hs : S t₀ = W t₀) (t : ℝ) : U t = V t ∧ S t = W t := by
  let a := fun t => -(α * K ^ 2) * (cos (u t) ^ 2 - sin (u t) ^ 2) * (U t - V t)
  have h₁ (r : ℝ) : HasDerivAt (fun x => U x - V x) (α * (S r - W r)) r := by
    rw [mul_sub]
    exact (h r).1.sub (h' r).1
  have h₂ (r : ℝ) : HasDerivAt (fun x => S x - W x) (a r) r := by
    unfold a
    rw [mul_sub]
    exact (h r).2.sub (h' r).2
  have hb (r : ℝ) : |a r| ≤ |α * K ^ 2| * |U r - V r| := by
    have htrig : |cos (u r) ^ 2 - sin (u r) ^ 2| ≤ 1 := by
      exact abs_le.mpr (by constructor <;>
        nlinarith [sin_sq_add_cos_sq (u r), sq_nonneg (sin (u r)), sq_nonneg (cos (u r))])
    unfold a
    rw [abs_mul, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) htrig)
      (abs_nonneg _)
  have ht := unique_zero (abs_nonneg _) h₁ h₂ hb
    ⟨sub_eq_zero.mpr hu, sub_eq_zero.mpr hs⟩ t
  exact ⟨sub_eq_zero.mp ht.1, sub_eq_zero.mp ht.2⟩

/-- Any first variation starting along the field remains the same
multiple of the field at the other end of the fixed-duration arc. -/
theorem Solves.transport {α K c a : ℝ} {u s U S : ℝ → ℝ}
    (h : Solves α K u s) (hv : Variation α K u U S)
    (ha : (U a, S a) = c • field α K (u a, s a)) (b : ℝ) :
    (U b, S b) = c • field α K (u b, s b) := by
  have hb := hv.unique (h.field_variation c) (congrArg Prod.fst ha)
    (congrArg Prod.snd ha) b
  exact Prod.ext hb.1 hb.2


/-! ## Matching against the stable graph -/

/-- Determinant with the tangent (G'(s),1) of the stable graph. -/
def Transverse (G : ℝ → ℝ) (p v : ℝ × ℝ) : Prop :=
  v.1 - deriv G p.2 * v.2 ≠ 0

theorem Transverse.smul {G : ℝ → ℝ} {p v : ℝ × ℝ}
    (h : Transverse G p v) {c : ℝ} (hc : c ≠ 0) : Transverse G p (c • v) := by
  unfold Transverse at *
  change c * v.1 - deriv G p.2 * (c * v.2) ≠ 0
  rw [mul_left_comm _ c, ← mul_sub]
  exact mul_ne_zero hc h

/-- The limiting determinant divided by s tends to α. This calculation
uses the tangent of the graph at the origin, without introducing a
family of adjustable times. -/
theorem transverse_near {α K : ℝ} {G : ℝ → ℝ}
    (hα : 0 < α) (hG : ContDiffAt ℝ 1 G 0) (hz : G 0 = 0) (hd : deriv G 0 = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → Transverse G (G s, s) (field α K (G s, s)) := by
  have hsin : HasDerivAt (fun x => sin (G x)) 0 0 := by
    simpa [hd] using! hG.differentiableAt_one.hasDerivAt.sin
  have hquot : Tendsto (fun x => sin (G x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    convert hsin.tendsto_slope using 1
    ext x
    simp [slope_def_field, hz]
  have hder : ContinuousAt (deriv G) 0 := (hG.derivWithin (m := 0) (by simp)).continuousAt
  have hcos : ContinuousAt (fun s => cos (G s)) 0 := continuous_cos.continuousAt.comp hG.continuousAt
  have ht : Tendsto (fun s =>
      α - deriv G s * (-(α * K ^ 2) * (sin (G s) / s) * cos (G s)))
      (𝓝[≠] (0 : ℝ)) (𝓝 α) := by
    simpa using (hder.continuousWithinAt (s := {0}ᶜ) |>.tendsto.mul
      ((hquot.const_mul (-(α * K ^ 2))).mul
        (hcos.continuousWithinAt (s := {0}ᶜ)).tendsto)).const_sub α
  filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually (lt_mem_nhds hα))] with s hs
  intro hne
  have hm := mul_ne_zero (show _ ≠ (0 : ℝ) from (hs hne).ne') hne
  simp only [Transverse, field]
  convert hm using 2
  field_simp

/-- A point of the local stable graph, reached along a direction
transverse to its tangent. W restricts the graph to any chosen germ. -/
def Hits (G : ℝ → ℝ) (W : Set ℝ) (p v : ℝ × ℝ) : Prop :=
  p.2 ∈ W ∧ p.2 ≠ 0 ∧ p.1 = G p.2 ∧ DifferentiableAt ℝ G p.2 ∧ Transverse G p v


/-- An explicit phase bracket for the last switch. At the two turning
points the values of u-G(s) are opposite. An interior zero necessarily
has nonzero s. -/
theorem final_phase {α K : ℝ} {G : ℝ → ℝ} {W : Set ℝ}
    (hα : 0 < α) (hK : 0 < K) (hG : ContDiffAt ℝ 1 G 0) (hz : G 0 = 0)
    (hd : deriv G 0 = 0) (hW : W ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 →
      ∃ φ ∈ Ioo (π / 2) (π + π / 2),
        Hits G W (ellipse K r φ) (field α K (ellipse K r φ)) := by
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ W ∧ DifferentiableAt ℝ G s ∧
      (s ≠ 0 → Transverse G (G s, s) (field α K (G s, s))) := by
    filter_upwards [hW, hG.eventually (by simp), transverse_near (K := K) hα hG hz hd]
      with s hs hGs hts
    exact ⟨hs, hGs.differentiableAt_one, hts⟩
  obtain ⟨δ, hδ, hnear'⟩ := Metric.eventually_nhds_iff.mp hnear
  have ht : Tendsto (fun r : ℝ => |K * r|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul K).abs
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with r hr
  intro hr'
  have hs (φ : ℝ) : dist (K * r * cos φ) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one φ)).trans_lt hr
  let F := fun φ => arcsin (r * sin φ) - G (K * r * cos φ)
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun φ => ?_
    exact (continuous_arcsin.comp (continuous_const.mul continuous_sin)).continuousAt.sub
      ((hnear' (hs φ)).2.1.continuousAt.comp (f := fun x => K * r * cos x)
        (continuous_const.mul continuous_cos).continuousAt)
  have hl : F (π / 2) = arcsin r := by simp [F, hz]
  have hu : F (π + π / 2) = -arcsin r := by simp [F, sin_add, cos_add, hz]
  have hpi : π / 2 ≤ π + π / 2 := le_add_of_nonneg_left pi_pos.le
  have hzero : 0 ∈ F '' Icc (π / 2) (π + π / 2) := by
    rcases le_total (arcsin r) 0 with h | h
    · exact intermediate_value_Icc hpi hc.continuousOn
        ⟨by rw [hl]; exact h, by rw [hu]; exact neg_nonneg.mpr h⟩
    · exact intermediate_value_Icc' hpi hc.continuousOn
        ⟨by rw [hu]; exact neg_nonpos.mpr h, by rw [hl]; exact h⟩
  obtain ⟨φ, hφ, he⟩ := hzero
  have hneq : arcsin r ≠ 0 := mt arcsin_eq_zero_iff.mp hr'
  have hleft : π / 2 < φ := hφ.1.lt_of_ne (by rintro rfl; exact hneq (hl.symm.trans he))
  have hright : φ < π + π / 2 := hφ.2.lt_of_ne (by
    rintro rfl
    exact (neg_ne_zero.mpr hneq) (hu.symm.trans he))
  have hn : K * r * cos φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK.ne' hr') (cos_neg_of_pi_div_two_lt_of_lt hleft hright).ne
  obtain ⟨hw, hd', ht'⟩ := hnear' (hs φ)
  have heq : arcsin (r * sin φ) = G (K * r * cos φ) := sub_eq_zero.mp he
  refine ⟨φ, ⟨hleft, hright⟩, hw, hn, heq, hd', ?_⟩
  simp only [ellipse, heq]
  exact ht' hn


/-! ## Fixed-duration switching, including tangent vectors -/

/-- Position and velocity, together with their first variation. -/
abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

/-- A marked point with a tangent in the field direction. -/
def mark (α K c : ℝ) (p : ℝ × ℝ) : State := (p, c • field α K p)

/-- A positive-time solution and a first variation at the same two
times. The times never depend on an input variation. -/
def Flight (α K τ : ℝ) (x y : State) : Prop :=
  0 < τ ∧ ∃ u s U S : ℝ → ℝ, Solves α K u s ∧ Variation α K u U S ∧
    ((u 0, s 0), (U 0, S 0)) = x ∧ ((u τ, s τ), (U τ, S τ)) = y

theorem Solves.shift {α K : ℝ} {u s : ℝ → ℝ} (h : Solves α K u s) (a : ℝ) :
    Solves α K (fun t => u (t + a)) (fun t => s (t + a)) := by
  intro t
  have hh := (hasDerivAt_id' t).add_const a
  exact ⟨by simpa [Function.comp_def] using! (h (t + a)).1.comp_of_eq t hh rfl,
    by simpa [Function.comp_def] using! (h (t + a)).2.comp_of_eq t hh rfl⟩

theorem Solves.flight {α K a b : ℝ} {u s : ℝ → ℝ} (h : Solves α K u s)
    (hab : a < b) (c : ℝ) :
    Flight α K (b - a) (mark α K c (u a, s a)) (mark α K c (u b, s b)) := by
  have h' := h.shift a
  refine ⟨sub_pos.mpr hab, _, _, _, _, h', h'.field_variation c, ?_, ?_⟩
  · rw [zero_add]
    rfl
  · rw [sub_add_cancel]
    rfl

theorem ellipse_flight {α K r a b : ℝ} (hα : 0 < α) (hK : 0 < K) (hr : |r| < 1)
    (hab : a < b) (c : ℝ) :
    ∃ τ, Flight α K τ (mark α K c (ellipse K r a)) (mark α K c (ellipse K r b)) := by
  obtain ⟨T, _, _, hsol⟩ := ellipse_solves hα hK hr
  have h := hsol.flight (T.strictMono hab) c
  simp only [OrderIso.symm_apply_apply, Prod.mk.eta] at h
  exact ⟨_, h⟩

/-- At a zero of u the tangent is horizontal. -/
theorem start_switch {α β L H : ℝ} (hβ : 0 < β) (r c : ℝ) :
    mark α L c (0, H * r) = mark β H (c * α / β) (ellipse H r 0) := by
  simp [mark, field, ellipse, Prod.smul_mk]
  field_simp

/-- At the turning point the tangent is vertical. Changing fields
there introduces a second factor, giving (H/L)² after a full switch. -/
theorem turn_switch {α β L H : ℝ} (hβ : 0 < β) (hL : 0 < L) (r c : ℝ) :
    mark β H (c * α / β) (ellipse H r (π / 2)) =
      mark α L (c * (H / L) ^ 2) (ellipse L r (π / 2)) := by
  simp [mark, field, ellipse, Prod.smul_mk]
  field_simp


/-- A complete H arc followed by an L arc ending at any phase later
than the turn. The signed amplitude ratio r is common to both arcs. -/
theorem pair_flight {α β L H r φ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hH : 0 < H) (hr : |r| < 1)
    (hφ : π / 2 < φ) (c : ℝ) :
    ∃ a b y, Flight β H a (mark α L c (0, H * r)) y ∧
      Flight α L b y (mark α L (c * (H / L) ^ 2) (ellipse L r φ)) := by
  obtain ⟨a, ha⟩ := ellipse_flight hβ hH hr pi_div_two_pos (c * α / β)
  obtain ⟨b, hb⟩ := ellipse_flight hα hL hr hφ (c * (H / L) ^ 2)
  rw [← start_switch (L := L) hβ, turn_switch hβ hL] at ha
  exact ⟨a, b, _, ha, hb⟩

/-- Ordered pairs of durations, first H then L. -/
inductive Runs (α L β H : ℝ) : List (ℝ × ℝ) → State → State → Prop
  | nil (x) : Runs α L β H [] x x
  | cons {a b tail x y z w}
      (hi : Flight β H a x y) (lo : Flight α L b y z) (rest : Runs α L β H tail z w) :
      Runs α L β H ((a, b) :: tail) x w

theorem Runs.append {α L β H : ℝ} {p q : List (ℝ × ℝ)} {x y z : State}
    (h : Runs α L β H p x y) (h' : Runs α L β H q y z) :
    Runs α L β H (p ++ q) x z := by
  induction h with
  | nil => exact h'
  | cons hi lo _ ih => exact .cons hi lo (ih h')

theorem Runs.positive {α L β H : ℝ} {p : List (ℝ × ℝ)} {x y : State}
    (h : Runs α L β H p x y) : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2 := by
  induction h with
  | nil => simp
  | cons hi lo _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hi.1, lo.1⟩
    · exact ih t ht


/-- Signed amplitude ratio at the start of the n-th high arc. -/
def ratio (L H : ℝ) (n : ℕ) := (-(L / H)) ^ n * (L / H)

theorem ratio_bound {L H : ℝ} (hL : 0 < L) (h : L < H) (n : ℕ) :
    |ratio L H n| < 1 := by
  have hp := div_pos hL (hL.trans h)
  have hu := (div_lt_one (hL.trans h)).mpr h
  rw [ratio, abs_mul, abs_pow, abs_neg, abs_of_pos hp]
  exact (mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le hu.le)).trans_lt hu

theorem ratio_ne_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (n : ℕ) :
    ratio L H n ≠ 0 := by
  unfold ratio
  have hp := (div_pos hL hH).ne'
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hp)) hp

theorem ratio_limit {L H : ℝ} (hL : 0 < L) (h : L < H) :
    Tendsto (ratio L H) atTop (𝓝 0) := by
  have hr : |-(L / H)| < 1 := by
    rw [abs_neg, abs_of_pos (div_pos hL (hL.trans h))]
    exact (div_lt_one (hL.trans h)).mpr h
  unfold ratio
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (L / H)

/-- The transported tangent at a crossing is the product of the
amplification factors times the low vector field. -/
theorem complete_pairs {α β L H : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (h : L < H) (n : ℕ) :
    ∃ p : List (ℝ × ℝ), p.length = n ∧
      Runs α L β H p (mark α L 1 (0, L))
        (mark α L (((H / L) ^ 2) ^ n) (0, H * ratio L H n)) := by
  have hH := hL.trans h
  induction n with
  | zero =>
    simp only [ratio, pow_zero, one_mul, mul_div_cancel₀ _ hH.ne']
    exact ⟨[], rfl, .nil _⟩
  | succ n ih =>
    obtain ⟨p, hp, hrun⟩ := ih
    obtain ⟨a, b, y, ha, hb⟩ := pair_flight hα hβ hL hH (ratio_bound hL h n)
      (show π / 2 < π by linarith [pi_pos]) (((H / L) ^ 2) ^ n)
    have hpos : ellipse L (ratio L H n) π = (0, H * ratio L H (n + 1)) := by
      simp [ellipse, ratio, pow_succ]
      field_simp
    rw [hpos, ← pow_succ] at hb
    exact ⟨p ++ [(a, b)], by simp [hp], hrun.append (.cons ha hb (.nil _))⟩


/-- For every sufficiently large finite number of turns there is
a positive-duration schedule from the left separatrix crossing to
the stable graph. The transported separatrix tangent is transverse,
and the graph can be restricted to an arbitrarily small neighborhood.
All choices here precede discretization. -/
theorem transverse_schedule {α β L H : ℝ} {G : ℝ → ℝ} {W : Set ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (h : L < H)
    (hG : ContDiffAt ℝ 1 G 0) (hz : G 0 = 0) (hd : deriv G 0 = 0)
    (hW : W ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (p : List (ℝ × ℝ)) (y : State), p.length = n + 1 ∧
        Runs α L β H p (mark α L 1 (0, L)) y ∧ Hits G W y.1 y.2 := by
  have hH := hL.trans h
  filter_upwards [(ratio_limit hL h).eventually (final_phase hα hL hG hz hd hW)] with n hn
  obtain ⟨φ, hφ, hm⟩ := hn (ratio_ne_zero hL hH n)
  obtain ⟨p, hp, hrun⟩ := complete_pairs hα hβ hL h n
  obtain ⟨a, b, y, ha, hb⟩ :=
    pair_flight hα hβ hL hH (ratio_bound hL h n) hφ.1 (((H / L) ^ 2) ^ n)
  refine ⟨p ++ [(a, b)], _, by simp [hp], hrun.append (.cons ha hb (.nil _)), ?_⟩
  obtain ⟨hw, hne, he, hdiff, ht⟩ := hm
  exact ⟨hw, hne, he, hdiff, ht.smul (by positivity)⟩


/-! ## Area preservation and the left tail -/

/-- Alternating form, in the order position then momentum. -/
def area (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

theorem Variation.area_eq {α K : ℝ} {u U S V W : ℝ → ℝ}
    (hv : Variation α K u U S) (hw : Variation α K u V W) (a b : ℝ) :
    area (U a, S a) (V a, W a) = area (U b, S b) (V b, W b) := by
  let f t := area (U t, S t) (V t, W t)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    simp only [f, area]
    convert ((hv t).1.mul (hw t).2).sub ((hv t).2.mul (hw t).1) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) a b

/-- On the left separatrix the nonzero transported tangent tends to
zero towards the saddle. -/
theorem sep_field_limit {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    Tendsto (fun t => field α K (sep α K t, K * cos (sep α K t))) atBot (𝓝 0) := by
  have hc : Continuous (field α K) := by unfold field; fun_prop
  have he : field α K (-(π / 2), 0) = 0 := by simp [field]
  simpa only [Function.comp_def, he] using
    (hc.tendsto (-(π / 2), 0)).comp (sep_limit hα hK)

/-- Choosing the real separation parameter rather than a section angle
gives the tangent at the first switch directly. -/
theorem sep_mark (α K : ℝ) :
    mark α K 1 (sep α K 0, K * cos (sep α K 0)) = ((0, K), (α * K, 0)) := by
  simp [mark, sep_zero, field]

end Kirchhoff.Slow.Pendulum
