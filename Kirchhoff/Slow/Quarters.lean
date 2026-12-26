module

public import Kirchhoff.Slow.Pendulum
public import Kirchhoff.Dynamics.SmoothFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Hyperbolicity of the two limiting tail maps

The real pendulum flow is obtained from its bounded lift to
`(sin u, cos u, s)`. We keep the unwrapped angle in all return maps.
The right tail first spends one linear quarter period at the larger
value of `K` and then one at the smaller value. On the left, the time-one
map is diagonalized in the tangent basis of the two separatrices.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace Kirchhoff.Slow.Pendulum

/-! ## Completeness of the real flow -/

private def lifted (α K : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (α * z.2.2 * z.2.1, -(α * z.2.2) * z.1, -(α * K ^ 2) * z.1 * z.2.1)

private def invariant (K : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  z.1 ^ 2 + z.2.1 ^ 2 + (z.2.2 ^ 2 + K ^ 2 * z.1 ^ 2)

private theorem norm_le_invariant (K : ℝ) (z : ℝ × ℝ × ℝ) :
    ‖z‖ ≤ invariant K z + 1 := by
  have aux (x : ℝ) : |x| ≤ x ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  have hk : 0 ≤ K ^ 2 * z.1 ^ 2 := by positivity
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, invariant]
  exact ⟨(aux z.1).trans (by nlinarith), (aux z.2.1).trans (by nlinarith),
    (aux z.2.2).trans (by nlinarith)⟩

private theorem lifted_derivatives {α K t : ℝ} {z : ℝ → ℝ × ℝ × ℝ}
    (h : HasDerivAt z (lifted α K (z t)) t) :
    HasDerivAt (fun s => (z s).1) (α * (z t).2.2 * (z t).2.1) t ∧
    HasDerivAt (fun s => (z s).2.1) (-(α * (z t).2.2) * (z t).1) t ∧
    HasDerivAt (fun s => (z s).2.2) (-(α * K ^ 2) * (z t).1 * (z t).2.1) t := by
  have h' := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h',
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h'⟩

private theorem invariant_derivative {α K t : ℝ} {z : ℝ → ℝ × ℝ × ℝ}
    (h : HasDerivAt z (lifted α K (z t)) t) :
    HasDerivAt (fun s => invariant K (z s)) 0 t := by
  obtain ⟨ha, hb, hc⟩ := lifted_derivatives h
  convert ((ha.pow 2).add (hb.pow 2)).add ((hc.pow 2).add ((ha.pow 2).const_mul (K ^ 2))) using 1
  · rfl
  norm_num
  ring

private theorem exists_lifted (α K : ℝ) (y : ℝ × ℝ × ℝ) :
    ∃ z : ℝ → ℝ × ℝ × ℝ, z 0 = y ∧ ∀ t, HasDerivAt z (lifted α K (z t)) t := by
  have hF : ContDiff ℝ 1 (lifted α K) := by unfold lifted; fun_prop
  apply Modal.exists_global_of_bounded hF (norm_le_invariant K y)
  intro I z hI hc h₀ hinit hd t ht
  have he : invariant K (z t) = invariant K (z 0) :=
    hI.is_const_of_deriv_eq_zero hc (f := fun s => invariant K (z s))
      (fun s hs => (invariant_derivative (hd s hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (invariant_derivative (hd s hs)).deriv) ht h₀
  rw [hinit] at he
  rw [← he]
  exact norm_le_invariant K (z t)

/-- Integrating the lifted velocity recovers an actual real angle. -/
theorem exists_flow (α K : ℝ) (x : ℝ × ℝ) :
    ∃ f : ℝ → ℝ × ℝ, f 0 = x ∧ ∀ t, HasDerivAt f (field α K (f t)) t := by
  obtain ⟨z, hz, hd⟩ := exists_lifted α K (sin x.1, cos x.1, x.2)
  let u := fun t => x.1 + ∫ s in (0 : ℝ)..t, α * (z s).2.2
  have hc : Continuous (fun s => α * (z s).2.2) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
      (lifted_derivatives (hd t)).2.2.continuousAt)
  have hu (t : ℝ) : HasDerivAt u (α * (z t).2.2) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x.1
  have hzero : u 0 = x.1 := by simp [u]
  let e := fun t => (sin (u t) - (z t).1) ^ 2 + (cos (u t) - (z t).2.1) ^ 2
  have hde (t : ℝ) : HasDerivAt e 0 t := by
    obtain ⟨ha, hb, _⟩ := lifted_derivatives (hd t)
    convert (((hu t).sin.sub ha).pow 2).add (((hu t).cos.sub hb).pow 2) using 1
    norm_num
    ring
  have he (t : ℝ) : sin (u t) = (z t).1 ∧ cos (u t) = (z t).2.1 := by
    have het : e t = e 0 := is_const_of_deriv_eq_zero (fun s => (hde s).differentiableAt)
      (fun s => (hde s).deriv) t 0
    have h0 : e 0 = 0 := by simp [e, hzero, hz]
    exact ⟨sub_eq_zero.mp (sq_add_sq_eq_zero.mp (het.trans h0)).1,
      sub_eq_zero.mp (sq_add_sq_eq_zero.mp (het.trans h0)).2⟩
  refine ⟨fun t => (u t, (z t).2.2), by simp [hzero, hz], fun t => ?_⟩
  simp only [field, (he t).1, (he t).2]
  exact (hu t).prodMk (lifted_derivatives (hd t)).2.2

/-- Time-t map of the pendulum on the real lift. -/
def flow (α K t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (exists_flow α K z).choose t

@[simp] theorem flow_zero (α K : ℝ) (z : ℝ × ℝ) : flow α K 0 z = z :=
  (exists_flow α K z).choose_spec.1

theorem flow_derivative (α K : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => flow α K s z) (field α K (flow α K t z)) t :=
  (exists_flow α K z).choose_spec.2 t

theorem flow_solves (α K : ℝ) (z : ℝ × ℝ) :
    Solves α K (fun t => (flow α K t z).1) (fun t => (flow α K t z).2) := by
  intro t
  have h := flow_derivative α K z t
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

/-- Match an explicit orbit at a prescribed base time. -/
theorem Solves.advance {α K : ℝ} {u s : ℝ → ℝ} (h : Solves α K u s) (a t : ℝ) :
    flow α K t (u a, s a) = (u (a + t), s (a + t)) := by
  have hh : Solves α K (fun r => u (a + r)) (fun r => s (a + r)) := fun r =>
    ⟨(h (a + r)).1.comp_const_add a r, (h (a + r)).2.comp_const_add a r⟩
  apply Prod.ext
  · exact ((flow_solves α K (u a, s a)).unique hh (t₀ := 0) (by simp) (by simp) t).1
  · exact ((flow_solves α K (u a, s a)).unique hh (t₀ := 0) (by simp) (by simp) t).2

theorem flow_add (α K : ℝ) (z : ℝ × ℝ) (s t : ℝ) :
    flow α K (s + t) z = flow α K t (flow α K s z) :=
  ((flow_solves α K z).advance s t).symm

@[simp] theorem flow_cancel (α K t : ℝ) (z : ℝ × ℝ) :
    flow α K (-t) (flow α K t z) = z := by
  rw [← flow_add, add_neg_cancel, flow_zero]

/-- Equilibrium on the left tail. -/
def left : ℝ × ℝ := (-(π / 2), 0)

@[simp] theorem flow_left (α K t : ℝ) : flow α K t left = left := by
  have he : Solves α K (fun _ => -(π / 2)) (fun _ => 0) := by
    intro r
    simp only [mul_zero, cos_neg, cos_pi_div_two]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  exact he.advance 0 t

@[simp] theorem flow_origin (α K t : ℝ) : flow α K t 0 = 0 := by
  have he : Solves α K (fun _ => 0) (fun _ => 0) := by
    intro r
    simp only [sin_zero, mul_zero, zero_mul]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  exact he.advance 0 t


/-! ## First variation and explicit fundamental matrices -/

theorem contDiff_field : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    field p.1.1 p.1.2 p.2) := by
  unfold field
  fun_prop

theorem fderiv_field (α K : ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ (field α K) z v =
      (α * v.2, -(α * K ^ 2) * (cos z.1 ^ 2 - sin z.1 ^ 2) * v.1) := by
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h' := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul α
  have hd := h'.prodMk ((h.sin.const_mul (-(α * K ^ 2))).mul h.cos)
  simp only [Pi.mul_apply] at hd
  unfold field
  rw [hd.fderiv]
  simp
  ring

/-- Fundamental solution about the origin. -/
def oscillator (α K t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos (α * K * t) * v.1 + sin (α * K * t) * v.2 / K,
   -K * sin (α * K * t) * v.1 + cos (α * K * t) * v.2)

@[simp] theorem oscillator_zero (α K : ℝ) (v : ℝ × ℝ) : oscillator α K 0 v = v := by
  simp [oscillator]

theorem oscillator_variation (α : ℝ) {K : ℝ} (hK : 0 < K) (v : ℝ × ℝ) :
    Variation α K (fun _ => 0) (fun t => (oscillator α K t v).1)
      (fun t => (oscillator α K t v).2) := by
  intro t
  have h := (hasDerivAt_id' t).const_mul (α * K)
  simp only [oscillator, cos_zero, sin_zero]
  constructor
  · convert (h.cos.mul_const v.1).add ((h.sin.mul_const v.2).div_const K) using 1
    field_simp
  · convert ((h.sin.const_mul (-K)).mul_const v.1).add (h.cos.mul_const v.2) using 1
    field_simp
    ring

/-- The times are held fixed when differentiating with respect to the input. -/
def quarterTime (α K : ℝ) : ℝ := π / (2 * (α * K))

theorem quarterTime_pos {α K : ℝ} (hα : 0 < α) (hK : 0 < K) : 0 < quarterTime α K := by
  unfold quarterTime
  positivity

theorem quarterTime_eq {α K D : ℝ} (hα : 0 < α) (hK : 0 < K) (hD : D = α * K ^ 2) :
    quarterTime α K = π / (2 * √(α * D)) := by
  rw [hD, show α * (α * K ^ 2) = (α * K) ^ 2 by ring, Real.sqrt_sq (mul_pos hα hK).le]
  rfl

theorem oscillator_quarter {α K : ℝ} (hα : 0 < α) (hK : 0 < K) (v : ℝ × ℝ) :
    oscillator α K (quarterTime α K) v = (v.2 / K, -K * v.1) := by
  have hq : α * K * quarterTime α K = π / 2 := by
    unfold quarterTime
    field_simp
  simp [oscillator, hq]

/-- One complete period at the right end. -/
def cycle (αL L αH H : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  flow αL L (quarterTime αL L) ∘ flow αH H (quarterTime αH H)

@[simp] theorem cycle_zero (αL L αH H : ℝ) : cycle αL L αH H 0 = 0 := by
  simp [cycle]

/-- Continuous linear quarter turn in the energy coordinates. -/
def quarterLin (K : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (K⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-K) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem quarterLin_apply (K : ℝ) (v : ℝ × ℝ) :
    quarterLin K v = (v.2 / K, -K * v.1) := by
  simp [quarterLin, div_eq_mul_inv, mul_comm]

/-- Derivative in the order of composition, high followed by low. -/
def cycleLin (L H : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  quarterLin L ∘L quarterLin H

theorem cycleLin_apply (L H : ℝ) (v : ℝ × ℝ) :
    cycleLin L H v = (-H / L * v.1, -L / H * v.2) := by
  simp only [cycleLin, ContinuousLinearMap.comp_apply, quarterLin_apply]
  ext <;> ring

/-- Eigenvectors at the left equilibrium are (1,K) and (1,-K). -/
def eigen (K : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  (a + b).prod (K • (a - b))

theorem eigen_apply (K : ℝ) (v : ℝ × ℝ) :
    eigen K v = (v.1 + v.2, K * (v.1 - v.2)) := rfl

/-- Projection to the coordinates of the two eigenlines. -/
def eigenInv (K : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := K⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ
  ((2 : ℝ)⁻¹ • (a + b)).prod ((2 : ℝ)⁻¹ • (a - b))

theorem eigenInv_apply (K : ℝ) (v : ℝ × ℝ) :
    eigenInv K v = ((v.1 + v.2 / K) / 2, (v.1 - v.2 / K) / 2) := by
  simp [eigenInv, div_eq_mul_inv, mul_comm]
  ring

theorem eigenInv_eigen {K : ℝ} (hK : 0 < K) (v : ℝ × ℝ) :
    eigenInv K (eigen K v) = v := by
  rw [eigenInv_apply, eigen_apply]
  ext <;> dsimp <;> field_simp <;> ring

theorem eigen_eigenInv {K : ℝ} (hK : 0 < K) (v : ℝ × ℝ) :
    eigen K (eigenInv K v) = v := by
  rw [eigenInv_apply, eigen_apply]
  ext <;> dsimp <;> field_simp <;> ring

/-- Fundamental solution at the left equilibrium in the physical plane
for a variation with prescribed eigenline coordinates. -/
def saddle (α K t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  eigen K (exp (α * K * t) * v.1, exp (-(α * K) * t) * v.2)

@[simp] theorem saddle_zero (α K : ℝ) (v : ℝ × ℝ) : saddle α K 0 v = eigen K v := by
  simp [saddle]

theorem saddle_variation (α K : ℝ) (v : ℝ × ℝ) :
    Variation α K (fun _ => left.1) (fun t => (saddle α K t v).1)
      (fun t => (saddle α K t v).2) := by
  intro t
  have h₁ := ((hasDerivAt_id' t).const_mul (α * K)).exp.mul_const v.1
  have h₂ := ((hasDerivAt_id' t).const_mul (-(α * K))).exp.mul_const v.2
  simp only [saddle, eigen_apply, left, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
  constructor
  · convert h₁.add h₂ using 1
    ring
  · convert (h₁.sub h₂).const_mul K using 1
    ring

/-- Centered and diagonalized left flow. -/
def leftBlock (α K t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  eigenInv K (flow α K t (left + eigen K v) - left)

@[simp] theorem leftBlock_zero (α K t : ℝ) : leftBlock α K t 0 = 0 := by
  simp [leftBlock]


/-! ## Smooth nonlinear returns and their derivatives -/

theorem contDiff_flow_joint : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
    flow p.1.1.1 p.1.1.2 p.2 p.1.2) :=
  SmoothFlow.contDiff_flow
    (F := fun p : ℝ × ℝ => field p.1 p.2)
    (Φ := fun (p : ℝ × ℝ) z t => flow p.1 p.2 t z)
    contDiff_field (fun p => flow_zero p.1 p.2)
    (fun p => flow_derivative p.1 p.2) (fun p => flow_add p.1 p.2)

theorem contDiff_flow (α K t : ℝ) : ContDiff ℝ ∞ (flow α K t) :=
  contDiff_flow_joint.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => (((α, K), x), t)))

theorem flow_variation (α K : ℝ) (z v : ℝ × ℝ) :
    Variation α K (fun t => (flow α K t z).1)
      (fun t => (fderiv ℝ (flow α K t) z v).1)
      (fun t => (fderiv ℝ (flow α K t) z v).2) := by
  intro t
  have hd := SmoothFlow.hasDerivAt_variation
    (F := fun p : ℝ × ℝ => field p.1 p.2)
    (Φ := fun (p : ℝ × ℝ) y s => flow p.1 p.2 s y)
    contDiff_field (fun p => flow_zero p.1 p.2)
    (fun p => flow_derivative p.1 p.2) (fun p => flow_add p.1 p.2) (α,K) z v t
  rw [fderiv_field] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩

@[simp] theorem fderiv_flow_zero (α K : ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ (flow α K 0) z v = v := by
  rw [show flow α K 0 = id from funext (flow_zero α K), fderiv_id]
  rfl

/-- At a fixed time the actual derivative transports the autonomous field. -/
theorem fderiv_flow_field (α K t : ℝ) (z : ℝ × ℝ) (c : ℝ) :
    fderiv ℝ (flow α K t) z (c • field α K z) = c • field α K (flow α K t z) := by
  exact (flow_solves α K z).transport (flow_variation α K z (c • field α K z))
    (a := 0) (c := c) (by simp only [flow_zero, fderiv_flow_zero]) t

theorem fderiv_flow_origin (α : ℝ) {K : ℝ} (hK : 0 < K) (t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (flow α K t) 0 v = oscillator α K t v := by
  have h := flow_variation α K 0 v
  simp only [flow_origin, Prod.fst_zero] at h
  have hv := h.unique (oscillator_variation α hK v) (t₀ := 0) (by simp) (by simp) t
  exact Prod.ext hv.1 hv.2

theorem hasFDerivAt_quarter {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    HasFDerivAt (flow α K (quarterTime α K)) (quarterLin K) 0 := by
  apply ((contDiff_flow α K _).differentiable (by simp) 0).hasFDerivAt.congr_fderiv
  exact ContinuousLinearMap.ext fun v => by
    rw [fderiv_flow_origin α hK, oscillator_quarter hα hK, quarterLin_apply]

theorem hasFDerivAt_cycle {αL L αH H : ℝ} (hαL : 0 < αL) (hL : 0 < L)
    (hαH : 0 < αH) (hH : 0 < H) :
    HasFDerivAt (cycle αL L αH H) (cycleLin L H) 0 := by
  have hh : HasFDerivAt (flow αL L (quarterTime αL L)) (quarterLin L)
      (flow αH H (quarterTime αH H) 0) := by
    rw [flow_origin]
    exact hasFDerivAt_quarter hαL hL
  exact hh.comp 0 (hasFDerivAt_quarter hαH hH)

theorem contDiff_cycle (αL L αH H : ℝ) : ContDiff ℝ ∞ (cycle αL L αH H) :=
  (contDiff_flow αL L _).comp (contDiff_flow αH H _)

/-- The receiving tail has a vertical stable direction and a horizontal
unstable direction, although each separate oscillator is elliptic. -/
theorem cycle_hyperbolic {αL L αH H : ℝ} (hαL : 0 < αL) (hL : 0 < L)
    (hαH : 0 < αH) (hLH : L < H) :
    1 < |-H / L| ∧ |-L / H| < 1 ∧ ContDiff ℝ 1 (cycle αL L αH H) ∧
      cycle αL L αH H 0 = 0 ∧
      ∀ v, fderiv ℝ (cycle αL L αH H) 0 v = (-H / L * v.1, -L / H * v.2) := by
  have hH := hL.trans hLH
  refine ⟨?_, ?_, (contDiff_cycle _ _ _ _).of_le (by simp), cycle_zero _ _ _ _, ?_⟩
  · rwa [abs_div, abs_neg, abs_of_pos hH, abs_of_pos hL, one_lt_div hL]
  · rwa [abs_div, abs_neg, abs_of_pos hL, abs_of_pos hH, div_lt_one hH]
  · intro v
    rw [(hasFDerivAt_cycle hαL hL hαH hH).fderiv, cycleLin_apply]

theorem fderiv_flow_left (α K t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (flow α K t) left (eigen K v) = saddle α K t v := by
  have h := flow_variation α K left (eigen K v)
  simp only [flow_left] at h
  have hv := h.unique (saddle_variation α K v) (t₀ := 0) (by simp) (by simp) t
  exact Prod.ext hv.1 hv.2

theorem contDiff_leftBlock (α K t : ℝ) : ContDiff ℝ ∞ (leftBlock α K t) :=
  (eigenInv K).contDiff.comp (((contDiff_flow α K t).comp
    (contDiff_const.add (eigen K).contDiff)).sub contDiff_const)

private theorem fderiv_center (f : ℝ × ℝ → ℝ × ℝ)
    (B C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x v : ℝ × ℝ) (hf : Differentiable ℝ f) :
    fderiv ℝ (fun y => B (f (x + C y) - x)) 0 v = B (fderiv ℝ f x (C v)) := by
  have hg := (C.hasFDerivAt (x := 0)).const_add x
  have hd := B.hasFDerivAt.comp 0 (((hf (x + C 0)).hasFDerivAt.comp 0 hg).sub_const x)
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp

theorem fderiv_leftBlock (α : ℝ) {K : ℝ} (hK : 0 < K) (t : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (leftBlock α K t) 0 v =
      (exp (α * K * t) * v.1, exp (-(α * K) * t) * v.2) := by
  unfold leftBlock
  rw [fderiv_center _ _ _ _ _ ((contDiff_flow α K t).differentiable (by simp)),
    fderiv_flow_left, saddle, eigenInv_eigen hK]

/-- The left time-one return is a saddle in the separatrix coordinates. -/
theorem leftBlock_hyperbolic {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    1 < |exp (α * K)| ∧ |exp (-(α * K))| < 1 ∧ ContDiff ℝ 1 (leftBlock α K 1) ∧
      leftBlock α K 1 0 = 0 ∧
      ∀ v, fderiv ℝ (leftBlock α K 1) 0 v = (exp (α * K) * v.1, exp (-(α * K)) * v.2) := by
  refine ⟨?_, ?_, (contDiff_leftBlock _ _ _).of_le (by simp), leftBlock_zero _ _ _, ?_⟩
  · rw [abs_of_pos (exp_pos _), one_lt_exp_iff]
    exact mul_pos hα hK
  · rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hα hK)
  · intro v
    simp only [fderiv_leftBlock α hK, mul_one]


/-! ## Uniform estimates used by the word discretization -/

theorem field_deriv_bound (α K : ℝ) (x : ℝ × ℝ) :
    ‖fderiv ℝ (field α K) x‖ ≤ max |α| |α * K ^ 2| := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (le_max_left _ _))
  intro v
  rw [fderiv_field, norm_prod_le_iff]
  simp only [Real.norm_eq_abs, ← cos_two_mul', abs_mul, abs_neg]
  constructor
  · exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
  · have hc := mul_le_of_le_one_right (mul_nonneg (abs_nonneg α) (abs_nonneg (K ^ 2)))
      (abs_cos_le_one (2 * x.1))
    exact mul_le_mul (hc.trans (le_max_right _ _)) (le_max_left _ _) (abs_nonneg _)
      (by positivity)

theorem field_deriv_lip (α K : ℝ) (x y : ℝ × ℝ) :
    ‖fderiv ℝ (field α K) x - fderiv ℝ (field α K) y‖ ≤ 2 * |α * K ^ 2| * ‖x - y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖fderiv ℝ (field α K) x v - fderiv ℝ (field α K) y v‖ ≤ _
  rw [fderiv_field, fderiv_field, norm_prod_le_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, Real.norm_eq_abs, ← cos_two_mul']
  refine ⟨by positivity, ?_⟩
  have hu : |x.1 - y.1| ≤ ‖x - y‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs]
    exact le_max_left _ _
  have hv : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hc := abs_cos_sub_cos_le (2 * x.1) (2 * y.1)
  rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hc
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_neg]
  calc
    _ ≤ |α * K ^ 2| * (2 * ‖x - y‖) * ‖v‖ :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_left hu zero_le_two)) (abs_nonneg _)) hv
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Energy bounds the second coordinate for the entire trajectory,
without a restriction on the chosen duration. -/
theorem flow_velocity_bound (α K R : ℝ) {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) (t : ℝ) :
    |(flow α K t z).2| ≤ R + |K| := by
  have hR := (norm_nonneg z).trans hz
  have he := (flow_solves α K z).energy_eq t 0
  rw [flow_zero, energy, energy] at he
  have hv : |z.2| ≤ R := by simpa using (norm_prod_le_iff.mp hz).2
  have hv' := (sq_le_sq₀ (abs_nonneg _) hR).mpr hv
  rw [sq_abs] at hv'
  have hsin : sin z.1 ^ 2 ≤ 1 := by
    nlinarith [sin_sq_add_cos_sq z.1, sq_nonneg (cos z.1)]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have hk : 0 ≤ K ^ 2 * sin (flow α K t z).1 ^ 2 := by positivity
  nlinarith [mul_le_of_le_one_right (sq_nonneg K) hsin, sq_abs K,
    mul_nonneg hR (abs_nonneg K)]

theorem field_flow_bound (α K R : ℝ) {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) (t : ℝ) :
    ‖field α K (flow α K t z)‖ ≤ max (|α| * (R + |K|)) |α * K ^ 2| := by
  rw [field, norm_prod_le_iff]
  simp only [Real.norm_eq_abs, abs_mul, abs_neg]
  refine ⟨(mul_le_mul_of_nonneg_left (flow_velocity_bound α K R hz t)
    (abs_nonneg α)).trans (le_max_left _ _), ?_⟩
  exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    ((mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (le_max_right _ _))

end Kirchhoff.Slow.Pendulum
