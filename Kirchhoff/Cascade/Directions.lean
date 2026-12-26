module

public import Kirchhoff.Cascade.UniformInverse
public import Kirchhoff.Cascade.Products
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped RealInnerProductSpace InnerProduct Topology
open Filter Module
noncomputable section

/-!
# Passive boundary lines and propagation in a frequency band

The plane has its Euclidean norm. Products are composed from right to left, so
a decomposition `P = T * S` reads as a prefix `S` followed by a suffix `T`.
All the transfers used to define the boundary line are the same as the ones
used to propagate it back through the band.
-/

namespace Kirchhoff.Cascade.Directions

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Op := Plane →L[ℝ] Plane

local instance : Fact (finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

/-- Orientation of the two physical coordinates in their prescribed order. -/
def orient : Orientation ℝ Plane (Fin 2) := (EuclideanSpace.basisFun _ _).toBasis.orientation

/-- Counterclockwise quarter turn. -/
def J : Plane ≃ₗᵢ[ℝ] Plane := orient.rightAngleRotation

/-- Conjugating the transpose by a quarter turn gives the plane adjugate. -/
def adjugate (P : Op) : Op :=
  J.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L (P† ∘L
    J.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Orthogonal defect of a product relative to the selected unit vector. -/
def defect (P : Op) (e : Plane) : Op := P - (innerSL ℝ ((P†) e)).smulRight e

/-- The preimage with prescribed scalar projection 1 and minimum norm. -/
def zStar (P : Op) (e : Plane) : Plane := (‖(P†) e‖ ^ 2)⁻¹ • ((P†) e)

/-- Oriented generator, with the normalization fixed by `e`. -/
def axis (P : Op) (e : Plane) : Plane := P (zStar P e)

/-- Boundary line at the inner end. -/
def line (P : Op) (e : Plane) : Submodule ℝ Plane := ℝ ∙ axis P e

/-- Scalar perpendicular projection onto the positive unit normal. -/
def perp (P : Op) (e : Plane) : Plane →L[ℝ] ℝ :=
  innerSL ℝ (‖axis P e‖⁻¹ • J (axis P e))

variable {P Q S T : Op} {e x : Plane} {D c δ ε C : ℝ}

theorem area_map (P : Op) (x y : Plane) :
    orient.areaForm (P x) (P y) = P.det * orient.areaForm x y := by
  have heq : ![P x, P y] = P.toLinearMap ∘ ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [orient.areaForm_to_volumeForm, orient.areaForm_to_volumeForm,
    orient.volumeForm_robust (EuclideanSpace.basisFun _ _) rfl, heq, Basis.det_comp]

theorem adjugate_apply (P : Op) (x : Plane) :
    adjugate P x = J.symm ((P†) (J x)) := rfl

theorem adjugate_mul_apply (P : Op) (x : Plane) :
    adjugate P (P x) = P.det • x := by
  apply J.injective
  rw [adjugate_apply, LinearIsometryEquiv.apply_symm_apply, map_smul]
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
  exact (orient.inner_rightAngleRotation_left (P x) (P y)).trans
    ((area_map P x y).trans (congrArg (P.det * ·)
      (orient.inner_rightAngleRotation_left x y).symm))

theorem inv_apply (h : P.det = 1) (x : Plane) :
    adjugate P (P x) = x := by rw [adjugate_mul_apply, h, one_smul]

theorem apply_inv (h : P.det = 1) (x : Plane) :
    P (adjugate P x) = x := by
  have hi : Function.Injective P := (show Function.LeftInverse (adjugate P) P from
    inv_apply h).injective
  obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective (f := P.toLinearMap) hi x
  exact congrArg P (inv_apply h y)

@[simp] theorem adjugate_mul (h : P.det = 1) : adjugate P * P = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact inv_apply h x

@[simp] theorem mul_adjugate (h : P.det = 1) : P * adjugate P = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact apply_inv h x

theorem adjugate_sub (P Q : Op) : adjugate (P - Q) = adjugate P - adjugate Q := by
  apply ContinuousLinearMap.ext
  intro x
  change J.symm (((P - Q)†) (J x)) = J.symm ((P†) (J x)) - J.symm ((Q†) (J x))
  rw [map_sub, ← map_sub J.symm]
  rfl

theorem adjugate_smul (r : ℝ) (P : Op) : adjugate (r • P) = r • adjugate P := by
  apply ContinuousLinearMap.ext
  intro x
  change J.symm (((r • P)†) (J x)) = r • J.symm ((P†) (J x))
  rw [map_smulₛₗ, conj_trivial, ← map_smul J.symm]
  rfl

theorem norm_adjugate (P : Op) : ‖adjugate P‖ = ‖P‖ := by
  have hn : ‖P†‖ = ‖P‖ := LinearIsometryEquiv.norm_map _ _
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_) ?_
  · rw [adjugate_apply, LinearIsometryEquiv.norm_map]
    simpa only [hn, LinearIsometryEquiv.norm_map] using (P†).le_opNorm (J x)
  · rw [← hn]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    simpa only [adjugate_apply, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.apply_symm_apply] using (adjugate P).le_opNorm (J.symm x)

/-- The reverse transfer errors are exactly as large as the forward ones. -/
theorem norm_adjugate_sub (P Q : Op) :
    ‖adjugate P - adjugate Q‖ = ‖P - Q‖ := by rw [← adjugate_sub, norm_adjugate]

theorem continuous_adjugate : Continuous adjugate :=
  (show Isometry adjugate from Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, norm_adjugate_sub, dist_eq_norm]).continuous

theorem adjugate_prod (P Q : Op) : adjugate (P * Q) = adjugate Q * adjugate P := by
  apply ContinuousLinearMap.ext
  intro x
  change J.symm (((P ∘L Q)†) (J x)) =
    J.symm ((Q†) (J (J.symm ((P†) (J x)))))
  rw [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-! ## Normalization and empty bands -/

theorem pull_ne_zero (hP : P.det = 1) (he : ‖e‖ = 1) : (P†) e ≠ 0 := by
  intro h
  have ht := ContinuousLinearMap.adjoint_inner_left P (adjugate P e) e
  rw [h, inner_zero_left, apply_inv hP, real_inner_self_eq_norm_sq, he] at ht
  norm_num at ht

theorem norm_zStar (P : Op) (e : Plane) : ‖zStar P e‖ = ‖(P†) e‖⁻¹ := by
  rw [zStar, norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖(P†) e‖ = 0
  · simp [h]
  · field_simp

theorem normalized (h : (P†) e ≠ 0) : ⟪e, axis P e⟫ = 1 := by
  rw [axis, ← ContinuousLinearMap.adjoint_inner_left, zStar,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))

theorem axis_ne_zero (h : (P†) e ≠ 0) : axis P e ≠ 0 := by
  intro hx
  have hh := normalized h
  rw [hx, inner_zero_right] at hh
  exact zero_ne_one hh

theorem one_le_norm_axis (h : (P†) e ≠ 0) (he : ‖e‖ = 1) : 1 ≤ ‖axis P e‖ := by
  simpa only [normalized h, abs_one, he, one_mul] using abs_real_inner_le_norm e (axis P e)

theorem zStar_min (x : Plane) (hx : ⟪e, P x⟫ = 1) : ‖zStar P e‖ ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm ((P†) e) x
  rw [ContinuousLinearMap.adjoint_inner_left, hx, abs_one] at h
  have hn : 0 < ‖(P†) e‖ := by
    by_contra! hz
    linarith [mul_nonpos_of_nonpos_of_nonneg hz (norm_nonneg x)]
  rw [norm_zStar, inv_le_iff_one_le_mul₀ hn, mul_comm]
  exact h

theorem empty_band (he : ‖e‖ = 1) :
    zStar 1 e = e ∧ axis 1 e = e ∧ line 1 e = ℝ ∙ e := by
  have hz : zStar 1 e = e := by
    rw [zStar, ContinuousLinearMap.adjoint_one]
    change (‖e‖ ^ 2)⁻¹ • e = e
    simp [he]
  have ha : axis 1 e = e := hz
  exact ⟨hz, ha, by rw [line, ha]⟩

theorem mem_line_iff (h : (P†) e ≠ 0) :
    x ∈ line P e ↔ x = ⟪e, x⟫ • axis P e := by
  rw [line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    rw [real_inner_smul_right, normalized h, mul_one]
  · exact fun hx => ⟨⟪e, x⟫, hx.symm⟩

/-! ## Quantitative stability of the choice -/

theorem defect_apply (P : Op) (e x : Plane) :
    defect P e x = P x - ⟪e, P x⟫ • e := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem defect_sub (P Q : Op) (e : Plane) :
    defect (P - Q) e = defect P e - defect Q e := by
  apply ContinuousLinearMap.ext
  intro x
  change defect (P - Q) e x = defect P e x - defect Q e x
  rw [defect_apply, defect_apply, defect_apply]
  change P x - Q x - ⟪e, P x - Q x⟫ • e = _
  rw [inner_sub_right, sub_smul]
  abel

theorem defect_smul (r : ℝ) (P : Op) (e : Plane) :
    defect (r • P) e = r • defect P e := by
  apply ContinuousLinearMap.ext
  intro x
  change defect (r • P) e x = r • defect P e x
  rw [defect_apply, defect_apply, smul_sub]
  change r • P x - ⟪e, r • P x⟫ • e = _
  rw [real_inner_smul_right, mul_smul]

theorem norm_defect (P : Op) (he : ‖e‖ = 1) : ‖defect P e‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine le_trans ?_ (P.le_opNorm x)
  rw [defect_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm (P x), norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs]
  nlinarith [sq_nonneg ⟪e, P x⟫]

theorem norm_le_pull_add_defect (P : Op) (he : ‖e‖ = 1) :
    ‖P‖ ≤ ‖(P†) e‖ + ‖defect P e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h : P x = ⟪(P†) e, x⟫ • e + defect P e x := by
    rw [defect_apply, ContinuousLinearMap.adjoint_inner_left, add_sub_cancel]
  calc
    ‖P x‖ = ‖⟪(P†) e, x⟫ • e + defect P e x‖ := congrArg _ h
    _ ≤ ‖⟪(P†) e, x⟫ • e‖ + ‖defect P e x‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, he, mul_one, add_mul]
      exact add_le_add (abs_real_inner_le_norm _ _) ((defect P e).le_opNorm x)

theorem defect_zStar (h : (P†) e ≠ 0) :
    defect P e (zStar P e) = axis P e - e := by
  rw [defect_apply]
  change axis P e - ⟪e, axis P e⟫ • e = _
  rw [normalized h, one_smul]

theorem axis_error (h : (P†) e ≠ 0) :
    ‖axis P e - e‖ ≤ ‖defect P e‖ / ‖(P†) e‖ := by
  rw [← defect_zStar h, div_eq_mul_inv, ← norm_zStar]
  exact (defect P e).le_opNorm _

/-- Defects cost at most the full perturbation, without a dimension factor. -/
theorem perturb (he : ‖e‖ = 1) (hP : c * D ≤ ‖P‖) (hd : ‖defect P e‖ ≤ δ * D)
    (hq : ‖Q - P‖ ≤ ε * D) :
    (c - ε) * D ≤ ‖Q‖ ∧ ‖defect Q e‖ ≤ (δ + ε) * D ∧
    (c - δ - 2 * ε) * D ≤ ‖(Q†) e‖ := by
  have h₁ := norm_sub_norm_le P Q
  rw [norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le (defect Q e) (defect P e)
  rw [← defect_sub] at h₂
  have h₃ := norm_defect (Q - P) he
  have h₄ := norm_le_pull_add_defect Q he
  constructor
  · linarith
  constructor <;> linarith

/-- Division by the reference product of divisors. -/
theorem norm_normalize (hD : 0 < D) (P : Op) : ‖D⁻¹ • P‖ = ‖P‖ / D := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]

/-- Lower bound and angular error for a nonempty band, with the reference
divisors kept fixed even for the perturbed product `Q`. -/
theorem nonempty_band (he : ‖e‖ = 1) (hD : 0 < D) (hc : 0 < c)
    (hP : c ≤ ‖D⁻¹ • P‖) (hd : ‖defect (D⁻¹ • P) e‖ ≤ δ)
    (hq : ‖D⁻¹ • Q - D⁻¹ • P‖ ≤ ε) (hs : δ + 2 * ε ≤ c / 2) :
    (c / 2) * D ≤ ‖(Q†) e‖ ∧ (Q†) e ≠ 0 ∧
    ⟪e, axis Q e⟫ = 1 ∧ ‖axis Q e - e‖ ≤ 2 * (δ + ε) / c := by
  rw [norm_normalize hD, le_div_iff₀ hD] at hP
  rw [defect_smul, norm_normalize hD, div_le_iff₀ hD] at hd
  rw [← smul_sub D⁻¹ Q P, norm_normalize hD, div_le_iff₀ hD] at hq
  obtain ⟨_, hdef, htr⟩ := perturb he hP hd hq
  have hl : (c / 2) * D ≤ ‖(Q†) e‖ :=
    (mul_le_mul_of_nonneg_right (by linarith : c / 2 ≤ c - δ - 2 * ε) hD.le).trans htr
  have hlp : 0 < (c / 2) * D := by positivity
  have hn := norm_pos_iff.mp (hlp.trans_le hl)
  refine ⟨hl, hn, normalized hn, (axis_error hn).trans ?_⟩
  calc
    ‖defect Q e‖ / ‖(Q†) e‖ ≤ ‖defect Q e‖ / ((c / 2) * D) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hlp hl
    _ ≤ ((δ + ε) * D) / ((c / 2) * D) := div_le_div_of_nonneg_right hdef hlp.le
    _ = _ := by field_simp

/-- Uniformly bounded action of an arbitrary prefix on the chosen preimage. -/
theorem prefix_bound (hD : 0 < D) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : (c / 2) * D ≤ ‖(P†) e‖) (hS : ‖S‖ ≤ C * D) :
    ‖S (zStar P e)‖ ≤ 2 * C / c := by
  have hlp : 0 < (c / 2) * D := by positivity
  refine (S.le_opNorm _).trans ?_
  rw [norm_zStar, mul_inv_le_iff₀ (hlp.trans_le hl)]
  exact hS.trans (calc
    C * D = (2 * C / c) * ((c / 2) * D) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity))

/-- Exact cancellation, on the selected line, of a suffix of the same product. -/
theorem outward_eq (h : (P†) e ≠ 0) (hP : P = T * S) (hT : T.det = 1)
    (hx : x ∈ line P e) :
    adjugate T x = ⟪e, x⟫ • S (zStar P e) := by
  have ha : adjugate T (axis P e) = S (zStar P e) := by
    rw [axis, hP]
    exact inv_apply hT _
  calc
    adjugate T x = adjugate T (⟪e, x⟫ • axis P e) :=
      congrArg (adjugate T) ((mem_line_iff h).mp hx)
    _ = _ := by rw [map_smul, ha]

/-- The outward cost is independent of the norm of the unscaled inverse. -/
theorem outward_bound (he : ‖e‖ = 1) (hD : 0 < D) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : (c / 2) * D ≤ ‖(P†) e‖) (hP : P = T * S) (hT : T.det = 1)
    (hS : ‖S‖ ≤ C * D) (hx : x ∈ line P e) :
    ‖adjugate T x‖ ≤ (2 * C / c) * ‖x‖ := by
  have hn := norm_pos_iff.mp ((show 0 < (c / 2) * D by positivity).trans_le hl)
  rw [outward_eq hn hP hT hx, norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul (prefix_bound hD hc hC hl hS) ?_ (abs_nonneg _) (by positivity)
  simpa only [he, one_mul] using abs_real_inner_le_norm e x

/-! ## Scalar boundary equation -/

theorem perp_apply (P : Op) (e x : Plane) :
    perp P e x = ‖axis P e‖⁻¹ * orient.areaForm (axis P e) x := by
  change ⟪‖axis P e‖⁻¹ • orient.rightAngleRotation (axis P e), x⟫ = _
  rw [real_inner_smul_left, Orientation.inner_rightAngleRotation_left]

theorem perp_axis (P : Op) (e : Plane) : perp P e (axis P e) = 0 := by
  rw [perp_apply, Orientation.areaForm_apply_self, mul_zero]

theorem norm_perp (h : (P†) e ≠ 0) : ‖perp P e‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (axis_ne_zero h)
  change ‖InnerProductSpace.toDual ℝ Plane (‖axis P e‖⁻¹ • J (axis P e))‖ = 1
  rw [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]

theorem mem_line_iff_perp (h : (P†) e ≠ 0) :
    x ∈ line P e ↔ perp P e x = 0 := by
  rw [line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    rw [map_smul, perp_axis, smul_zero]
  · intro hx
    have hn := norm_ne_zero_iff.mpr (axis_ne_zero h)
    rw [perp_apply, mul_eq_zero, or_iff_right (inv_ne_zero hn)] at hx
    refine ⟨⟪axis P e, x⟫ / ‖axis P e‖ ^ 2, ext_inner_right ℝ fun y => ?_⟩
    have hi := orient.inner_mul_inner_add_areaForm_mul_areaForm (axis P e) x y
    rw [hx, zero_mul, add_zero] at hi
    rw [real_inner_smul_left, div_mul_eq_mul_div, hi, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

theorem perp_line (h : (P†) e ≠ 0) : LinearMap.ker (perp P e).toLinearMap = line P e := by
  ext x
  exact (mem_line_iff_perp h).symm

theorem affine_boundary (h : (P†) e ≠ 0) (a w : Plane) :
    a + w ∈ line P e ↔ perp P e w = -perp P e a := by
  rw [mem_line_iff_perp h, map_add, add_comm, eq_neg_iff_add_eq_zero]

/-! ## Continuous dependence on trial data -/

variable {X : Type*} [TopologicalSpace X] {A : X → Op} {v : X → Plane}

theorem continuous_zStar (hA : Continuous A) (hv : Continuous v)
    (hn : ∀ t, ((A t)†) (v t) ≠ 0) :
    Continuous fun t => zStar (A t) (v t) := by
  have hq : Continuous fun t => ((A t)†) (v t) :=
    (ContinuousLinearMap.adjoint.continuous.comp hA).clm_apply hv
  exact ((hq.norm.pow 2).inv₀ fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn t))).smul hq

theorem continuous_axis (hA : Continuous A) (hv : Continuous v)
    (hn : ∀ t, ((A t)†) (v t) ≠ 0) :
    Continuous fun t => axis (A t) (v t) :=
  hA.clm_apply (continuous_zStar hA hv hn)

theorem continuous_perp (hA : Continuous A) (hv : Continuous v)
    (hn : ∀ t, ((A t)†) (v t) ≠ 0) :
    Continuous fun t => perp (A t) (v t) := by
  have h := continuous_axis hA hv hn
  exact (innerSL ℝ).continuous.comp
    ((h.norm.inv₀ fun t => norm_ne_zero_iff.mpr (axis_ne_zero (hn t))).smul (J.continuous.comp h))

theorem continuous_outward (hA : Continuous A) (hv : Continuous v) :
    Continuous fun t => adjugate (A t) (v t) :=
  (continuous_adjugate.comp hA).clm_apply hv

/-! ## Coordinates for matching to sections written as ordered pairs -/

abbrev Pair := ℝ × ℝ
abbrev PairOp := Pair →L[ℝ] Pair

/-- The same ordered coordinates with the maximum norm. -/
def asPair : Plane ≃L[ℝ] Pair :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem asPair_apply (x : Plane) : asPair x = (x 0, x 1) := rfl

@[simp] theorem asPair_symm_fst (x : Pair) : asPair.symm x 0 = x.1 := rfl

@[simp] theorem asPair_symm_snd (x : Pair) : asPair.symm x 1 = x.2 := rfl

theorem asPair_bound (x : Plane) : ‖asPair x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨PiLp.norm_apply_le x 0, PiLp.norm_apply_le x 1⟩

theorem asPair_symm_bound (x : Pair) : ‖asPair.symm x‖ ≤ 2 * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ≤ _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  nlinarith [(sq_le_sq₀ (norm_nonneg x.1) (norm_nonneg x)).mpr h₁,
    (sq_le_sq₀ (norm_nonneg x.2) (norm_nonneg x)).mpr h₂, sq_nonneg ‖x‖]

/-- Continuous algebra equivalence respecting composition. -/
def ofPairOp : PairOp ≃A[ℝ] Op := asPair.symm.conjContinuousAlgEquiv

theorem ofPairOp_apply (F : PairOp) (x : Plane) :
    ofPairOp F x = asPair.symm (F (asPair x)) := rfl

@[simp] theorem ofPairOp_det (F : PairOp) : (ofPairOp F).det = F.det :=
  LinearMap.det_conj F.toLinearMap asPair.symm.toLinearEquiv

theorem pair_det (F : PairOp) :
    F.det = (F (1, 0)).1 * (F (0, 1)).2 - (F (0, 1)).1 * (F (1, 0)).2 := by
  change LinearMap.det F.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  rfl

theorem ofPairOp_bound (F : PairOp) : ‖ofPairOp F‖ ≤ 2 * ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ofPairOp_apply, mul_assoc]
  exact (asPair_symm_bound _).trans <| mul_le_mul_of_nonneg_left
    ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (asPair_bound x) (norm_nonneg _)))
    (by norm_num)

/-! ## Limits uniform over all band indices -/

/-- A unit normal differs from its limiting normal by at most twice the
error in the oriented generator. -/
theorem perp_error (he : ‖e‖ = 1) (h : (P†) e ≠ 0) :
    ‖perp P e - innerSL ℝ (J e)‖ ≤ 2 * ‖axis P e - e‖ := by
  have h₁ := one_le_norm_axis h he
  have hn : 0 < ‖axis P e‖ := lt_of_lt_of_le zero_lt_one h₁
  have h₂ : ‖‖axis P e‖⁻¹ • J (axis P e) - J (axis P e)‖ ≤ ‖axis P e - e‖ := by
    have heq : ‖axis P e‖⁻¹ • J (axis P e) - J (axis P e) =
        (‖axis P e‖⁻¹ - 1) • J (axis P e) := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ h₁)), neg_sub, sub_mul,
      one_mul, inv_mul_cancel₀ hn.ne']
    simpa only [he] using norm_sub_norm_le (axis P e) e
  change ‖InnerProductSpace.toDual ℝ Plane (‖axis P e‖⁻¹ • J (axis P e)) -
    InnerProductSpace.toDual ℝ Plane (J e)‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map, two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J (axis P e)) _).trans
  rw [← map_sub J, LinearIsometryEquiv.norm_map]
  exact add_le_add h₂ le_rfl

section Uniform

variable {ι : Type*} {l : Filter ι} {a b : ι → Op} {u : ι → Plane}
  {d g h : ι → ℝ}

/-- The index can include the cutoff, all trial coordinates, and a mark.
Empty bands may occur along an arbitrary subset of indices. -/
theorem axis_tendsto (hc : 0 < c)
    (he : ∀ᶠ i in l, ‖u i‖ = 1)
    (hD : ∀ᶠ i in l, 0 < d i)
    (hg : Tendsto g l (𝓝 0)) (hh : Tendsto h l (𝓝 0))
    (hband : ∀ᶠ i in l, b i = 1 ∨
      (c ≤ ‖(d i)⁻¹ • a i‖ ∧ ‖defect ((d i)⁻¹ • a i) (u i)‖ ≤ g i ∧
       ‖(d i)⁻¹ • b i - (d i)⁻¹ • a i‖ ≤ h i)) :
    Tendsto (fun i => axis (b i) (u i) - u i) l (𝓝 0) := by
  have hsmall : ∀ᶠ i in l, g i + 2 * h i < c / 2 :=
    (hg.add (hh.const_mul 2)).eventually_lt_const (by linarith)
  have hb : Tendsto (fun i => |2 * (g i + h i) / c|) l (𝓝 0) := by
    simpa using (((hg.add hh).const_mul 2).div_const c).abs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [he, hD, hband, hsmall] with i hei hdi hi hsi
  rcases hi with hi | ⟨h₁, h₂, h₃⟩
  · rw [hi, (empty_band hei).2.1, sub_self, norm_zero]
    exact abs_nonneg _
  · exact (nonempty_band hei hdi hc h₁ h₂ h₃ hsi.le).2.2.2.trans (le_abs_self _)

theorem perp_tendsto (he : ∀ᶠ i in l, ‖u i‖ = 1)
    (ha : ∀ᶠ i in l, (b i).det = 1)
    (ht : Tendsto (fun i => axis (b i) (u i) - u i) l (𝓝 0)) :
    Tendsto (fun i => perp (b i) (u i) - innerSL ℝ (J (u i))) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb := ht.norm.const_mul 2
  rw [norm_zero, mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [he, ha] with i hei hai
  exact perp_error hei (pull_ne_zero hai hei)

end Uniform

/-! ## Rank-one limits in the opposite time direction -/

theorem area_adjugate (P : Op) (x y : Plane) :
    orient.areaForm (adjugate P x) y = orient.areaForm x (P y) := by
  rw [← Orientation.inner_rightAngleRotation_left, ← Orientation.inner_rightAngleRotation_left]
  change ⟪J (J.symm ((P†) (J x))), y⟫ = ⟪J x, P y⟫
  rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

@[simp] theorem adjugate_adjugate (P : Op) : adjugate (adjugate P) = P := by
  apply ContinuousLinearMap.ext
  intro x
  apply J.injective
  refine ext_inner_right ℝ fun y => ?_
  change ⟪orient.rightAngleRotation _, y⟫ = ⟪orient.rightAngleRotation _, y⟫
  rw [Orientation.inner_rightAngleRotation_left, Orientation.inner_rightAngleRotation_left,
    area_adjugate, orient.areaForm_swap x, area_adjugate, orient.areaForm_swap y, neg_neg]

@[simp] theorem adjugate_zero : adjugate 0 = 0 :=
  norm_eq_zero.mp ((norm_adjugate 0).trans norm_zero)

@[simp] theorem adjugate_one : adjugate 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [adjugate_apply, ContinuousLinearMap.adjoint_one]
  exact J.symm_apply_apply x

theorem adjugate_ne_zero (h : P ≠ 0) : adjugate P ≠ 0 := by
  intro hz
  apply h
  rw [← adjugate_adjugate P, hz, adjugate_zero]

theorem det_adjugate (P : Op) : (adjugate P).det = P.det := by
  by_cases h : P = 0
  · rw [h, adjugate_zero]
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra! hall
    exact h (ContinuousLinearMap.ext hall)
  have ha := adjugate_mul_apply (adjugate P) (P x)
  rw [adjugate_adjugate, adjugate_mul_apply, map_smul] at ha
  exact ((smul_left_injective ℝ hx) ha).symm

theorem mul_adjugate_apply (P : Op) (x : Plane) :
    P (adjugate P x) = P.det • x := by
  simpa only [adjugate_adjugate, det_adjugate] using adjugate_mul_apply (adjugate P) x

theorem mem_span_of_area_zero (he : e ≠ 0) (hz : orient.areaForm e x = 0) :
    x ∈ ℝ ∙ e := by
  rw [Submodule.mem_span_singleton]
  refine ⟨⟪e, x⟫ / ‖e‖ ^ 2, ext_inner_right ℝ fun y => ?_⟩
  have hi := orient.inner_mul_inner_add_areaForm_mul_areaForm e x y
  rw [hz, zero_mul, add_zero] at hi
  rw [real_inner_smul_left, div_mul_eq_mul_div, hi,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr he))]

/-- Reversal interchanges the image and the kernel of a rank-one limit. -/
theorem ker_adjugate (hp : P ≠ 0) (hd : P.det = 0) :
    LinearMap.ker (adjugate P).toLinearMap = LinearMap.range P.toLinearMap := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change adjugate P x = 0 ↔ ∃ y, P y = x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ : ∃ y, P y ≠ 0 := by
      by_contra! hall
      exact hp (ContinuousLinearMap.ext hall)
    have hz : orient.areaForm (P y) x = 0 := by
      rw [orient.areaForm_swap, ← area_adjugate, hx, map_zero, LinearMap.zero_apply, neg_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (mem_span_of_area_zero hy hz)
    exact ⟨r • y, by rw [map_smul, hr]⟩
  · rintro ⟨y, rfl⟩
    rw [adjugate_mul_apply, hd, zero_smul]

theorem range_adjugate (hp : P ≠ 0) (hd : P.det = 0) :
    LinearMap.range (adjugate P).toLinearMap = LinearMap.ker P.toLinearMap := by
  simpa only [adjugate_adjugate] using
    (ker_adjugate (adjugate_ne_zero hp) ((det_adjugate _).trans hd)).symm

/-! ## Scaling whole bands and reversing signed half-stays -/

open Products Finset

theorem adjugate_pow (U : Op) (n : ℕ) : adjugate (U^n) = adjugate U ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, adjugate_prod, ih, pow_succ']

/-- Chronological transfer from the last return back to the first.
The recurrence appends each new inverse on the right. -/
def backwards (A : ℕ → Op) (r n : ℕ) : Op := adjugate (segment A r n)

@[simp] theorem backwards_zero (A : ℕ → Op) (r : ℕ) :
    backwards A r 0 = 1 := by simp [backwards]

theorem backwards_succ (A : ℕ → Op) (r n : ℕ) :
    backwards A r (n+1) = backwards A r n * adjugate (A (r+n)) := by
  rw [backwards, segment_succ, adjugate_prod]
  rfl

theorem backwards_add (A : ℕ → Op) (r n m : ℕ) :
    backwards A r (n+m) = backwards A r n * backwards A (r+n) m := by
  rw [backwards, segment_add, adjugate_prod]
  rfl

theorem backwards_error (A B : ℕ → Op) (r n : ℕ) :
    ‖backwards B r n - backwards A r n‖ = ‖segment B r n - segment A r n‖ :=
  norm_adjugate_sub _ _

theorem backwards_inv {A : ℕ → Op} (ha : ∀ j, (A j).det = 1) (r n : ℕ) :
    backwards A r n * segment A r n = 1 ∧ segment A r n * backwards A r n = 1 :=
  ⟨adjugate_mul (segment_det_one ha r n), mul_adjugate (segment_det_one ha r n)⟩

/-- Transfer normalized by the positive divisor prescribed at the reference,
or by a signed expanding eigenvalue along a single hyperbolic stay. -/
def scaled (A : ℕ → Op) (g : ℕ → ℝ) (j : ℕ) : Op := (g j)⁻¹ • A j

/-- Reference divisors multiplied over the given segment. -/
def divisor (g : ℕ → ℝ) (r n : ℕ) : ℝ := ∏ j ∈ range n, g (r+j)

@[simp] theorem divisor_zero (g : ℕ → ℝ) (r : ℕ) :
    divisor g r 0 = 1 := prod_range_zero _

theorem divisor_succ (g : ℕ → ℝ) (r n : ℕ) :
    divisor g r (n+1) = divisor g r n * g (r+n) := prod_range_succ _ _

theorem segment_scaled (A : ℕ → Op) (g : ℕ → ℝ) (r n : ℕ) :
    segment (scaled A g) r n = (divisor g r n)⁻¹ • segment A r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [segment_succ, ih, segment_succ A, divisor_succ, mul_inv_rev, scaled]
    apply ContinuousLinearMap.ext
    intro x
    change (g (r+n))⁻¹ • A (r+n) ((divisor g r n)⁻¹ • segment A r n x) =
      ((g (r+n))⁻¹ * (divisor g r n)⁻¹) • A (r+n) (segment A r n x)
    rw [map_smul, mul_smul]

theorem backwards_scaled (A : ℕ → Op) (g : ℕ → ℝ) (r n : ℕ) :
    backwards (scaled A g) r n = (divisor g r n)⁻¹ • backwards A r n := by
  rw [backwards, segment_scaled, adjugate_smul]
  rfl

theorem divisor_prefix {g : ℕ → ℝ} {r n : ℕ} (hg : ∀ j, 1 ≤ g j) :
    1 ≤ divisor g r n ∧ ∀ k ≤ n, divisor g r k ≤ divisor g r n := by
  have hb : ∀ m, 1 ≤ divisor g r m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [divisor_succ]
      exact one_le_mul_of_one_le_of_one_le ih (hg _)
  have hm : Monotone (divisor g r) := monotone_nat_of_le_succ fun j => by
    rw [divisor_succ]
    exact le_mul_of_one_le_right (zero_le_one.trans (hb _)) (hg _)
  exact ⟨hb _, fun _ hk => hm hk⟩

theorem divisor_pos {g : ℕ → ℝ} (hg : ∀ j, 1 ≤ g j) (r n : ℕ) :
    0 < divisor g r n := zero_lt_one.trans_le (divisor_prefix hg).1

theorem norm_scaled_sub {A B : ℕ → Op} {g : ℕ → ℝ}
    (hg : ∀ j, 1 ≤ g j) (j : ℕ) :
    ‖scaled B g j - scaled A g j‖ ≤ ‖B j - A j‖ := by
  rw [scaled, scaled, ← smul_sub (g j)⁻¹ (B j) (A j),
    norm_normalize (zero_lt_one.trans_le (hg j))]
  exact div_le_self (norm_nonneg _) (hg j)

variable {F G : ℕ → Op} {g : ℕ → ℝ} {n k : ℕ} {K ξ : ℝ}

/-- A uniform perturbation estimate on all prefixes. Here `ξ` bounds the sum
of unscaled errors along the whole band. -/
theorem scaled_perturbation (hK : 0 ≤ K) (hg : ∀ j, 1 ≤ g j)
    (hF : ∀ i j, i + j ≤ n → ‖segment (scaled F g) i j‖ ≤ K)
    (hξ : ∑ j ∈ range n, ‖G j - F j‖ ≤ ξ) (hk : k ≤ n) :
    ‖(divisor g 0 k)⁻¹ • segment G 0 k - (divisor g 0 k)⁻¹ • segment F 0 k‖ ≤
      K * (Real.exp (K * ξ) - 1) := by
  rw [← segment_scaled, ← segment_scaled]
  refine perturbation_le hK (fun i j _ hij => hF i j (by omega)) ?_
  simp only [Nat.zero_add]
  have h₁ : ∑ j ∈ range k, ‖scaled G g j - scaled F g j‖ ≤
      ∑ j ∈ range k, ‖G j - F j‖ :=
    sum_le_sum fun j _ => norm_scaled_sub hg j
  exact h₁.trans ((sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun j _ _ => norm_nonneg _)).trans hξ)

theorem scaled_prefix_bound (hK : 0 ≤ K) (hg : ∀ j, 1 ≤ g j)
    (hF : ∀ i j, i + j ≤ n → ‖segment (scaled F g) i j‖ ≤ K)
    (hξ : ∑ j ∈ range n, ‖G j - F j‖ ≤ ξ) (hk : k ≤ n) :
    ‖segment G 0 k‖ ≤ K * Real.exp (K * ξ) * divisor g 0 n := by
  have hb := scaled_perturbation hK hg hF hξ hk
  have ha := hF 0 k (by omega)
  rw [segment_scaled] at ha
  have hc := (norm_le_norm_sub_add _ _).trans (add_le_add hb ha)
  rw [norm_normalize (divisor_pos hg _ _), div_le_iff₀ (divisor_pos hg _ _)] at hc
  rw [show K * (Real.exp (K * ξ) - 1) + K = K * Real.exp (K * ξ) by ring] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left ((divisor_prefix hg).2 _ hk) (by positivity))

/-- Selection and propagation on one actual band. The reference estimates
are needed only when the band is nonempty. All prefix and suffix transfers
here use the actual family `G`, including the product defining `line`. -/
theorem band_bound (he : ‖e‖ = 1) (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 2)
    (hg : ∀ j, 1 ≤ g j) (hG : ∀ j, (G j).det = 1)
    (hF : ∀ i j, i + j ≤ n → ‖segment (scaled F g) i j‖ ≤ K)
    (hξ : ∑ j ∈ range n, ‖G j - F j‖ ≤ ξ)
    (hgap : n ≠ 0 → c ≤ ‖segment (scaled F g) 0 n‖ ∧
      ‖defect (segment (scaled F g) 0 n) e‖ ≤ δ)
    (hδ : 0 ≤ δ) (hs : δ + 2 * (K * (Real.exp (K * ξ) - 1)) ≤ c / 2) :
    let P := segment G 0 n
    (c / 2) * divisor g 0 n ≤ ‖(P†) e‖ ∧ ⟪e, axis P e⟫ = 1 ∧
    ‖axis P e - e‖ ≤ 2 * (δ + K * (Real.exp (K * ξ) - 1)) / c ∧
    ∀ k ≤ n, ‖segment G 0 k (zStar P e)‖ ≤ 2 * (K * Real.exp (K * ξ)) / c ∧
      ∀ x ∈ line P e,
        backwards G k (n-k) x = ⟪e, x⟫ • segment G 0 k (zStar P e) ∧
        ‖backwards G k (n-k) x‖ ≤ (2 * (K * Real.exp (K * ξ)) / c) * ‖x‖ := by
  have hD := divisor_pos hg 0 n
  have hp := scaled_perturbation hK hg hF hξ le_rfl
  have hboth : (c / 2) * divisor g 0 n ≤ ‖((segment G 0 n)†) e‖ ∧
      ‖axis (segment G 0 n) e - e‖ ≤ 2 * (δ + K * (Real.exp (K * ξ) - 1)) / c := by
    by_cases hn : n = 0
    · have hε := (norm_nonneg _).trans hp
      subst n
      rw [divisor_zero, segment_zero, ContinuousLinearMap.adjoint_one, (empty_band he).2.1,
        sub_self, norm_zero, mul_one]
      change c / 2 ≤ ‖e‖ ∧ _
      exact ⟨by rw [he]; linarith, by positivity⟩
    · obtain ⟨h₁, h₂⟩ := hgap hn
      rw [segment_scaled] at h₁ h₂
      obtain ⟨hl, _, _, hd⟩ := nonempty_band he hD hc h₁ h₂ hp hs
      exact ⟨hl, hd⟩
  have hne := pull_ne_zero (segment_det_one hG 0 n) he
  refine ⟨hboth.1, normalized hne, hboth.2, ?_⟩
  intro k hk
  have hpre := scaled_prefix_bound hK hg hF hξ hk
  have hcost : 0 ≤ K * Real.exp (K * ξ) := by positivity
  have hsplit : segment G 0 n = segment G k (n-k) * segment G 0 k := by
    simpa only [Nat.zero_add, Nat.add_sub_of_le hk] using segment_add G 0 k (n-k)
  have htail := segment_det_one hG k (n-k)
  exact ⟨prefix_bound hD hc hcost hboth.1 hpre, fun _ hx =>
    ⟨outward_eq hne hsplit htail hx,
      outward_bound he hD hc hcost hboth.1 hsplit htail hpre hx⟩⟩

/-- The power at an outgoing elliptic mark acts on the right of the
limiting factor. The latter still has determinant one. -/
theorem outgoing_elliptic {U : Op} {q : ℝ} (hU : Elliptic.Hyp U)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖F j - U‖ ≤ C * q^j) (hF : ∀ j, (F j).det = 1) :
    ∃ B : Op, B.det = 1 ∧ IsUnit B ∧
      Tendsto (fun n => backwards F 0 n - B * adjugate U ^ n) atTop (𝓝 0) := by
  obtain ⟨L, hd, _, _, ht⟩ :=
    elliptic_half finrank_euclideanSpace_fin hU hC hq hq1 h hF
  refine ⟨adjugate L, by rw [det_adjugate, hd],
    unit_of_det_ne_zero (by rw [det_adjugate, hd]; exact one_ne_zero), ?_⟩
  have hrev := (continuous_adjugate.tendsto 0).comp ht
  simpa only [Function.comp_def, adjugate_zero, adjugate_sub, adjugate_prod,
    adjugate_pow, backwards] using hrev

/-- The expanding eigenspace for travel away from a cut is the stable
eigenspace for travel back to it. -/
theorem reverse_eigenvector {U : Op} {b : ℝ} (hU : U.det = 1) (hb : b ≠ 0)
    (v : Plane) : U v = b • v ↔ adjugate U v = b⁻¹ • v := by
  constructor
  · intro ht
    calc
      adjugate U v = adjugate U (b⁻¹ • U v) := by rw [ht, inv_smul_smul₀ hb]
      _ = b⁻¹ • v := by rw [map_smul, inv_apply hU]
  · intro ht
    calc
      U v = U (b • adjugate U v) := by rw [ht, smul_inv_smul₀ hb]
      _ = b • v := by rw [map_smul, apply_inv hU]

/-- The outgoing limit kills exactly the forward stable line at the
middle. Its range consists exactly of states with exponential backward
decay towards the middle, measured in physical coordinates. -/
theorem outgoing_hyperbolic {U : Op} {q : ℝ} (hU : U.det = 1)
    (ht : 2 < |Elliptic.tr U|) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ j, ‖F j - U‖ ≤ C * q^j) (hF : ∀ j, (F j).det = 1) :
    ∃ (b D : ℝ) (L : Op), 1 < |b| ∧ b + b⁻¹ = Elliptic.tr U ∧
      0 ≤ D ∧ (∀ r n, ‖backwards F r n‖ ≤ D * |b|^n) ∧
      Tendsto (fun n => (b⁻¹)^n • backwards F 0 n) atTop (𝓝 L) ∧
      L ≠ 0 ∧ finrank ℝ (LinearMap.range L.toLinearMap) = 1 ∧
      finrank ℝ (LinearMap.ker L.toLinearMap) = 1 ∧
      (∀ v, L v = 0 ↔ adjugate U v = b⁻¹ • v) ∧
      (∀ v, v ∈ LinearMap.range L.toLinearMap ↔ ∃ M θ : ℝ, 0 ≤ M ∧
        0 ≤ θ ∧ θ < 1 ∧ ∀ n : ℕ, ‖segment F 0 n v‖ ≤ M * θ^n) := by
  obtain ⟨b, D, L, hb, htr, hD, hbd, hlim, hne, hr, hk, him, hker⟩ :=
    hyperbolic_half finrank_euclideanSpace_fin hU ht hC hq hq1 h hF
  have hd : L.det = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hz
    rw [hz, finrank_bot] at hk
    exact Nat.zero_ne_one hk
  have h₁ := ker_adjugate hne hd
  have h₂ := range_adjugate hne hd
  refine ⟨b, D, adjugate L, hb, htr, hD, ?_, ?_, adjugate_ne_zero hne,
    by rw [h₂]; exact hk, by rw [h₁]; exact hr, ?_, ?_⟩
  · intro r n
    rw [backwards, norm_adjugate]
    exact hbd r n
  · have hv := (continuous_adjugate.tendsto L).comp hlim
    simpa only [Function.comp_def, adjugate_smul, backwards] using hv
  · intro v
    change v ∈ LinearMap.ker (adjugate L).toLinearMap ↔ _
    rw [h₁, him, reverse_eigenvector hU (root_ne_zero hb)]
  · intro v
    rw [h₂]
    exact hker v

section Families

variable {ι : Type*} {l : Filter ι} {a b : ι → ℕ → Op} {u : ι → Plane}
    {d : ι → ℕ → ℝ} {m : ι → ℕ} {err gap : ι → ℝ}

/-- Varying lengths, orientations, and trials. The single filter can encode
uniformity over all finite cutoffs, labels, and choices of trial coordinates.
The outgoing cost below is independent of each of these indices. -/
theorem uniform_bands (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 2)
    (he : ∀ᶠ i in l, ‖u i‖ = 1) (hd : ∀ᶠ i in l, ∀ j, 1 ≤ d i j)
    (hb : ∀ᶠ i in l, ∀ j, (b i j).det = 1)
    (ha : ∀ᶠ i in l, ∀ r k, r + k ≤ m i →
      ‖segment (scaled (a i) (d i)) r k‖ ≤ K)
    (herr : Tendsto err l (𝓝 0)) (hgap : Tendsto gap l (𝓝 0))
    (herr' : ∀ᶠ i in l, ∑ j ∈ range (m i), ‖b i j - a i j‖ ≤ err i)
    (hgap' : ∀ᶠ i in l, m i ≠ 0 → c ≤ ‖segment (scaled (a i) (d i)) 0 (m i)‖ ∧
        ‖defect (segment (scaled (a i) (d i)) 0 (m i)) (u i)‖ ≤ gap i) :
    Tendsto (fun i => axis (segment (b i) 0 (m i)) (u i) - u i) l (𝓝 0) ∧
    Tendsto (fun i => perp (segment (b i) 0 (m i)) (u i) - innerSL ℝ (J (u i))) l (𝓝 0) ∧
    ∀ᶠ i in l, ∀ k ≤ m i, ∀ x ∈ line (segment (b i) 0 (m i)) (u i),
      ‖backwards (b i) k (m i - k) x‖ ≤ (2 * (K + 1) / c) * ‖x‖ := by
  let cost := fun i => K * Real.exp (K * err i)
  let eps := fun i => K * (Real.exp (K * err i) - 1)
  have h₁ : Tendsto (fun i => Real.exp (K * err i)) l (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (K * 0)).comp (herr.const_mul K)
  have h₂ : Tendsto cost l (𝓝 K) := by simpa only [mul_one] using h₁.const_mul K
  have h₃ : Tendsto eps l (𝓝 0) := by simpa using (h₁.sub_const 1).const_mul K
  have haxis : Tendsto (fun i => axis (segment (b i) 0 (m i)) (u i) - u i) l (𝓝 0) := by
    apply axis_tendsto (a := fun i => segment (a i) 0 (m i))
      (d := fun i => divisor (d i) 0 (m i)) hc he _ hgap h₃
    · filter_upwards [hd, ha, herr', hgap'] with i hdi hai hei hgi
      by_cases hmi : m i = 0
      · left
        rw [hmi, segment_zero]
      right
      obtain ⟨hp, hq⟩ := hgi hmi
      rw [segment_scaled] at hp hq
      exact ⟨hp, hq, scaled_perturbation hK hdi hai hei le_rfl⟩
    · exact hd.mono fun i hdi => divisor_pos hdi _ _
  have hdet : ∀ᶠ i in l, (segment (b i) 0 (m i)).det = 1 :=
    hb.mono fun i hbi => segment_det_one hbi _ _
  refine ⟨haxis, perp_tendsto he hdet haxis, ?_⟩
  have hs : ∀ᶠ i in l, |gap i| + 2 * eps i < c / 2 :=
    (hgap.abs.add (h₃.const_mul 2)).eventually_lt_const (by rw [abs_zero]; linarith)
  have hsmall : ∀ᶠ i in l, cost i < K + 1 := h₂.eventually_lt_const (by linarith)
  filter_upwards [he, hd, hb, ha, herr', hgap', hs, hsmall] with
    i hei hdi hbi hai hei' hgi hsi hki
  intro k hk x hx
  have hg : m i ≠ 0 → c ≤ ‖segment (scaled (a i) (d i)) 0 (m i)‖ ∧
      ‖defect (segment (scaled (a i) (d i)) 0 (m i)) (u i)‖ ≤ |gap i| :=
    fun hn => ⟨(hgi hn).1, (hgi hn).2.trans (le_abs_self _)⟩
  have hbound := band_bound hei hK hc hc' hdi hbi hai hei' hg (abs_nonneg _) hsi.le
  refine ((hbound.2.2.2 k hk).2 x hx).2.trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hki.le (by norm_num)) hc.le)
    (norm_nonneg x)

end Families

/-! ## Continuous trial paths in either orientation -/

/-- Use when chronological time runs from the inner to the outer end.
The last chronological transfer is inverted first. -/
def reversed (F : ℕ → Op) (n j : ℕ) : Op := adjugate (F (n - (j+1)))

theorem segment_reversed (F : ℕ → Op) {r : ℕ} (h : r + k ≤ n) :
    segment (reversed F n) r k = backwards F (n - (r+k)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [segment_succ, ih (by omega), backwards, backwards, segment_succ_left, adjugate_prod,
      show n - (r + (k+1)) + 1 = n - (r+k) by omega]
    rfl

theorem reversed_det (hF : ∀ j, (F j).det = 1) (n j : ℕ) : (reversed F n j).det = 1 :=
  (det_adjugate _).trans (hF _)

theorem reversed_total_error (F G : ℕ → Op) (n : ℕ) :
    ∑ j ∈ range n, ‖reversed G n j - reversed F n j‖ =
      ∑ j ∈ range n, ‖G j - F j‖ := by
  simp only [reversed, norm_adjugate_sub]
  simpa only [Nat.sub_sub, add_comm] using
    sum_range_reflect (fun j => ‖G j - F j‖) n

/-- Continue the corrected inner endpoint `x` through the trial's own suffixes. -/
def extend (F : ℕ → Op) (n : ℕ) (x : Plane) (k : ℕ) : Plane :=
  backwards F k (n-k) x

@[simp] theorem extend_end (F : ℕ → Op) (n : ℕ) (x : Plane) : extend F n x n = x := by
  rw [extend, Nat.sub_self, backwards_zero]
  rfl

private theorem product_apply (P Q : Op) (x : Plane) : (P * Q) x = P (Q x) := rfl

theorem extend_step (hF : ∀ j, (F j).det = 1) (hk : k < n) (x : Plane) :
    F k (extend F n x k) = extend F n x (k+1) := by
  rw [extend, backwards, show n-k = n-(k+1)+1 by omega, segment_succ_left, adjugate_prod,
    product_apply, apply_inv (hF k)]
  rfl

/-- For the future band the outward extension agrees at every node with
ordinary chronological propagation from the corrected switch endpoint. -/
theorem extend_reversed (F : ℕ → Op) (hk : k ≤ n) (x : Plane) :
    extend (reversed F n) n x (n-k) = segment F 0 k x := by
  rw [extend, Nat.sub_sub_self hk, backwards, segment_reversed F (by omega),
    Nat.sub_add_cancel hk, Nat.sub_self, backwards, adjugate_adjugate]

theorem extend_reversed_step (F : ℕ → Op) (hk : k < n) (x : Plane) :
    F k (extend (reversed F n) n x (n-k)) = extend (reversed F n) n x (n-(k+1)) := by
  rw [extend_reversed F hk.le, extend_reversed F hk, segment_succ, Nat.zero_add]
  rfl

theorem extend_unique {z : ℕ → Plane} (hF : ∀ j, (F j).det = 1)
    (hz : ∀ j < n, F j (z j) = z (j+1)) (hx : z n = x) (hk : k ≤ n) :
    z k = extend F n x k := by
  suffices h : ∀ r m, r + m = n → segment F r m (z r) = x by
    rw [extend, backwards, ← h k (n-k) (Nat.add_sub_of_le hk)]
    exact (inv_apply (segment_det_one hF k (n-k)) _).symm
  intro r m
  induction m generalizing r with
  | zero =>
    intro hr
    rw [Nat.add_zero] at hr
    rw [segment_zero, hr]
    exact hx
  | succ m ih =>
    intro hr
    rw [segment_succ_left]
    change segment F (r+1) m (F r (z r)) = _
    rw [hz r (by omega)]
    exact ih (r+1) (by omega)

section Trial

variable {B : X → ℕ → Op} {z : X → Plane}

theorem continuous_segment (hB : ∀ j, Continuous fun t => B t j) (r n : ℕ) :
    Continuous fun t => segment (B t) r n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (hB (r+n)).mul ih

theorem continuous_reversed (hB : ∀ j, Continuous fun t => B t j) (n j : ℕ) :
    Continuous fun t => reversed (B t) n j :=
  continuous_adjugate.comp (hB _)

theorem continuous_extend (hB : ∀ j, Continuous fun t => B t j)
    (hz : Continuous z) (n k : ℕ) : Continuous fun t => extend (B t) n (z t) k :=
  continuous_outward (continuous_segment hB k (n-k)) hz

theorem continuous_boundary (hB : ∀ j, Continuous fun t => B t j)
    (hdet : ∀ t j, (B t j).det = 1) (hv : Continuous v)
    (he : ∀ t, ‖v t‖ = 1) (n : ℕ) :
    Continuous fun t => perp (segment (B t) 0 n) (v t) :=
  continuous_perp (continuous_segment hB 0 n) hv fun t =>
    pull_ne_zero (segment_det_one (hdet t) _ _) (he t)

end Trial

/-! ## Boundary rows in adapted frames -/

section Adapted

variable {f : Plane} {η a : ℝ}

/-- In the oriented frame `(e,f)`, take `e` along the limiting boundary line.
At a left endpoint it is the unstable unit vector, at a right endpoint the
stable one. Either order gives the same scalar boundary rule. -/
def tilt (P : Op) (e f : Plane) : ℝ := -perp P e e / perp P e f

/-- The perpendicular projection is close to the oriented area form even
when the limiting line varies with the band. -/
theorem perp_approx (he : ‖e‖ = 1) (h : (P†) e ≠ 0) (x : Plane) :
    |perp P e x - orient.areaForm e x| ≤ 2 * ‖axis P e - e‖ * ‖x‖ := by
  rw [← orient.inner_rightAngleRotation_left e x, ← Real.norm_eq_abs]
  exact ((perp P e - innerSL ℝ (J e)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (perp_error he h) (norm_nonneg _))

theorem tilt_control (he : ‖e‖ = 1) (h : (P†) e ≠ 0) (hη : 0 < η)
    (hf : ‖f‖ = 1) (hsep : η ≤ |orient.areaForm e f|)
    (hs : 2 * ‖axis P e - e‖ ≤ η / 2) :
    η / 2 ≤ |perp P e f| ∧ |tilt P e f| ≤ 4 * ‖axis P e - e‖ / η := by
  have hd := perp_approx he h f
  rw [hf, mul_one] at hd
  have hf₀ : η / 2 ≤ |perp P e f| := by
    have h₁ := norm_sub_norm_le (orient.areaForm e f) (perp P e f)
    rw [norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h₁
    linarith
  have he' := perp_approx he h e
  rw [he, mul_one, Orientation.areaForm_apply_self, sub_zero] at he'
  refine ⟨hf₀, ?_⟩
  rw [tilt, abs_div, abs_neg]
  calc
    _ ≤ 2 * ‖axis P e - e‖ / (η / 2) :=
      div_le_div₀ (by positivity) he' (by positivity) hf₀
    _ = _ := by
      field_simp
      ring

/-- Boundary datum scaled by the receiving weight. -/
def datum (P : Op) (e f x : Plane) (a : ℝ) : ℝ := -perp P e x / (a * perp P e f)

theorem adapted_boundary (h : (P†) e ≠ 0) (ha : 0 < a)
    (hd : perp P e f ≠ 0) (x : Plane) (u s : ℝ) :
    x + a • (u • e + s • f) ∈ line P e ↔
      s - tilt P e f * u = datum P e f x a := by
  rw [affine_boundary h, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_comm u, mul_comm s]
  exact UniformInverse.line_row ha hd _ _ _

theorem datum_bound (h : (P†) e ≠ 0) (ha : 0 < a)
    (hη : 0 < η) (hl : η / 2 ≤ |perp P e f|) (x : Plane) :
    |datum P e f x a| ≤ 2 * ‖x‖ / (a * η) := by
  have hx := (perp P e).le_opNorm x
  rw [norm_perp h, one_mul, Real.norm_eq_abs] at hx
  rw [datum, abs_div, abs_neg, abs_mul, abs_of_pos ha]
  calc
    _ ≤ ‖x‖ / (a * (η / 2)) :=
      div_le_div₀ (by positivity) hx (by positivity) (mul_le_mul_of_nonneg_left hl ha.le)
    _ = _ := by field_simp

theorem continuous_tilt {w : X → Plane}
    (hA : Continuous A) (hv : Continuous v) (hw : Continuous w)
    (hn : ∀ t, ((A t)†) (v t) ≠ 0) (hd : ∀ t, perp (A t) (v t) (w t) ≠ 0) :
    Continuous fun t => tilt (A t) (v t) (w t) := by
  have h := continuous_perp hA hv hn
  exact (h.clm_apply hv).neg.div (h.clm_apply hw) hd

theorem continuous_datum {w z : X → Plane} {r : X → ℝ}
    (hA : Continuous A) (hv : Continuous v) (hw : Continuous w) (hz : Continuous z)
    (hr : Continuous r) (hr₀ : ∀ t, 0 < r t)
    (hn : ∀ t, ((A t)†) (v t) ≠ 0) (hd : ∀ t, perp (A t) (v t) (w t) ≠ 0) :
    Continuous fun t => datum (A t) (v t) (w t) (z t) (r t) := by
  have h := continuous_perp hA hv hn
  exact (h.clm_apply hz).neg.div (hr.mul (h.clm_apply hw)) fun t =>
    mul_ne_zero (hr₀ t).ne' (hd t)

theorem tilt_tendsto {ι : Type*} {l : Filter ι} {p : ι → Op} {u v : ι → Plane}
    (hη : 0 < η) (he : ∀ᶠ i in l, ‖u i‖ = 1)
    (hf : ∀ᶠ i in l, ‖v i‖ = 1) (hd : ∀ᶠ i in l, (p i).det = 1)
    (hsep : ∀ᶠ i in l, η ≤ |orient.areaForm (u i) (v i)|)
    (ht : Tendsto (fun i => axis (p i) (u i) - u i) l (𝓝 0)) :
    Tendsto (fun i => tilt (p i) (u i) (v i)) l (𝓝 0) ∧
      ∀ᶠ i in l, η / 2 ≤ |perp (p i) (u i) (v i)| := by
  have hs : ∀ᶠ i in l, 2 * ‖axis (p i) (u i) - u i‖ < η / 2 :=
    (ht.norm.const_mul 2).eventually_lt_const (by rw [norm_zero]; linarith)
  have hb := ht.norm.const_mul 4 |>.div_const η
  rw [norm_zero, mul_zero, zero_div] at hb
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [he, hf, hd, hsep, hs] with i hei hfi hdi hsepi hsi
    rw [Real.norm_eq_abs]
    exact (tilt_control hei (pull_ne_zero hdi hei) hη hfi hsepi hsi.le).2
  · filter_upwards [he, hf, hd, hsep, hs] with i hei hfi hdi hsepi hsi
    exact (tilt_control hei (pull_ne_zero hdi hei) hη hfi hsepi hsi.le).1

end Adapted

/-! ## Selecting the limiting frame -/

/-- This form uses the physical orientation of the two coordinates. -/
def wedge (e f : Plane) : ℝ := orient.areaForm e f

theorem wedge_eq (e f : Plane) : wedge e f = e 0 * f 1 - f 0 * e 1 := by
  rw [wedge, orient.areaForm_to_volumeForm,
    orient.volumeForm_robust (EuclideanSpace.basisFun _ _) rfl, Basis.det_apply, Matrix.det_fin_two]
  rfl

private theorem norm_unit {y : Plane} (hy : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem end_frame {U : Op} (hU : U.det = 1) (ht : 2 < |Elliptic.tr U|) :
    ∃ (b : ℝ) (e f : Plane), 1 < |b| ∧ b + b⁻¹ = Elliptic.tr U ∧
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ U e = b • e ∧ U f = b⁻¹ • f ∧ wedge e f ≠ 0 := by
  obtain ⟨b, hb, htr⟩ := expanding_root ht
  obtain ⟨hp, hp₀, hp₁, _⟩ :=
    expanding_properties finrank_euclideanSpace_fin hU hb htr
  let P := expanding U b
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra! hall
    exact hp₀ (ContinuousLinearMap.ext hall)
  obtain ⟨y, hy⟩ : ∃ y, y - P y ≠ 0 := by
    by_contra! hall
    exact hp₁ (ContinuousLinearMap.ext fun y => (sub_eq_zero.mp (hall y)).symm)
  let e := ‖P x‖⁻¹ • P x
  let f := ‖y - P y‖⁻¹ • (y - P y)
  have he : ‖e‖ = 1 := norm_unit hx
  have hf : ‖f‖ = 1 := norm_unit hy
  have hpe : P e = e := by
    dsimp only [e]
    rw [map_smul, show P (P x) = P x from DFunLike.congr_fun hp x]
  have hpf : P f = 0 := by
    dsimp only [f]
    rw [map_smul, map_sub, show P (P y) = P y from DFunLike.congr_fun hp y, sub_self,
      smul_zero]
  refine ⟨b, e, f, hb, htr, he, hf, ?_, ?_, ?_⟩
  · exact (expanding_image hb hp e).mp ⟨e, hpe⟩
  · have ht' : U f = b⁻¹ • f + (b-b⁻¹) • P f :=
      DFunLike.congr_fun (expanding_decomposition U hb) f
    rw [ht', hpf, smul_zero, add_zero]
  · intro hz
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (mem_span_of_area_zero (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) hz)
    have hfix : P f = f := by rw [← hr, map_smul, hpe]
    rw [← hfix, hpf, norm_zero] at hf
    exact zero_ne_one hf

/-- A single gap and a single angle margin for a finite list of end blocks. -/
theorem finite_frames {ι : Type*} [Finite ι] (U : ι → Op)
    (hU : ∀ i, (U i).det = 1) (ht : ∀ i, 2 < |Elliptic.tr (U i)|) :
    ∃ (μ η : ℝ) (b : ι → ℝ) (e f : ι → Plane), 0 < μ ∧ 0 < η ∧
      (∀ j, Real.exp μ ≤ |b j| ∧ |(b j)⁻¹| ≤ Real.exp (-μ)) ∧
      ∀ j, 1 < |b j| ∧ b j + (b j)⁻¹ = Elliptic.tr (U j) ∧
        ‖e j‖ = 1 ∧ ‖f j‖ = 1 ∧ U j (e j) = b j • e j ∧
        U j (f j) = (b j)⁻¹ • f j ∧ η ≤ |wedge (e j) (f j)| := by
  classical
  choose b e f h using fun i => end_frame (hU i) (ht i)
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨1, 1, b, e, f, zero_lt_one, zero_lt_one, isEmptyElim, isEmptyElim⟩
  | inr hι =>
    let _ := Fintype.ofFinite ι
    obtain ⟨k, _, hmin⟩ := exists_min_image univ (fun i => |b i|) univ_nonempty
    obtain ⟨l, _, hang⟩ :=
      exists_min_image univ (fun i => |wedge (e i) (f i)|) univ_nonempty
    have hk := (h k).1
    have hk' := zero_lt_one.trans hk
    refine ⟨Real.log |b k|, |wedge (e l) (f l)|, b, e, f, Real.log_pos hk,
      abs_pos.mpr (h l).2.2.2.2.2.2, ?_, ?_⟩
    · intro j
      have hj : |b k| ≤ |b j| := hmin j (mem_univ _)
      rw [Real.exp_neg, Real.exp_log hk', abs_inv]
      exact ⟨hj, (inv_le_inv₀ (hk'.trans_le hj) hk').mpr hj⟩
    · intro j
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := h j
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, hang j (mem_univ _)⟩

section Frame

variable {e f : Plane} {η b : ℝ}

/-- Synthesis in unstable/stable coordinates, in that order. -/
def synth (e f : Plane) : Pair →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight f

theorem synth_apply (e f : Plane) (p : Pair) :
    synth e f p = p.1 • e + p.2 • f := rfl

theorem wedge_synth_right (e f : Plane) (p : Pair) :
    wedge e (synth e f p) = p.2 * wedge e f := by
  rw [synth_apply, wedge, map_add, map_smul, map_smul,
    Orientation.areaForm_apply_self, smul_zero, zero_add]
  rfl

theorem wedge_synth_left (e f : Plane) (p : Pair) :
    wedge (synth e f p) f = p.1 * wedge e f := by
  rw [wedge, orient.areaForm_swap, synth_apply, map_add, map_smul, map_smul,
    Orientation.areaForm_apply_self, smul_zero, add_zero, orient.areaForm_swap f e,
    smul_eq_mul, mul_neg, neg_neg]
  rfl

theorem synth_injective (h : wedge e f ≠ 0) : Function.Injective (synth e f) := by
  intro x y hxy
  apply Prod.ext
  · exact mul_right_cancel₀ h (by rw [← wedge_synth_left, hxy, wedge_synth_left])
  · exact mul_right_cancel₀ h (by rw [← wedge_synth_right, hxy, wedge_synth_right])

def frame (e f : Plane) (h : wedge e f ≠ 0) : Pair ≃L[ℝ] Plane :=
  ((synth e f).toLinearMap.linearEquivOfInjective (synth_injective h)
    asPair.symm.toLinearEquiv.finrank_eq).toContinuousLinearEquiv

theorem frame_apply (h : wedge e f ≠ 0) (p : Pair) :
    frame e f h p = p.1 • e + p.2 • f := rfl

theorem frame_bound (h : wedge e f ≠ 0) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (p : Pair) :
    ‖frame e f h p‖ ≤ 2 * ‖p‖ := by
  rw [frame_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, he, hf, mul_one, mul_one, two_mul]
  exact add_le_add (norm_fst_le p) (norm_snd_le p)

theorem frame_inverse_bound (h : wedge e f ≠ 0)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hη : 0 < η) (hsep : η ≤ |wedge e f|) (x : Plane) :
    ‖(frame e f h).symm x‖ ≤ ‖x‖ / η := by
  let p := (frame e f h).symm x
  have hp : synth e f p = x := (frame e f h).apply_symm_apply x
  change ‖p‖ ≤ _
  rw [Prod.norm_def, max_le_iff, le_div_iff₀ hη, le_div_iff₀ hη,
    Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · refine (mul_le_mul_of_nonneg_left hsep (abs_nonneg _)).trans ?_
    rw [← abs_mul, ← wedge_synth_left, hp, wedge]
    simpa only [hf, mul_one] using orient.abs_areaForm_le x f
  · refine (mul_le_mul_of_nonneg_left hsep (abs_nonneg _)).trans ?_
    rw [← abs_mul, ← wedge_synth_right, hp, wedge]
    simpa only [he, one_mul] using orient.abs_areaForm_le e x

theorem frame_diagonal {U : Op} (h : wedge e f ≠ 0)
    (he : U e = b • e) (hf : U f = b⁻¹ • f) (p : Pair) :
    (frame e f h).symm (U (frame e f h p)) = (b * p.1, b⁻¹ * p.2) := by
  apply (frame e f h).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, frame_apply, frame_apply, map_add,
    map_smul, map_smul, he, hf, smul_smul, smul_smul, mul_comm p.1, mul_comm p.2]

end Frame

/-- The empty-band line is exactly the corresponding eigenspace.
The eigenvalue may have either sign. -/
theorem empty_eigenline {U : Op} {b : ℝ} (hU : U.det = 1)
    (hb : |b| ≠ 1) (he : ‖e‖ = 1) (heig : U e = b • e) (x : Plane) :
    x ∈ line 1 e ↔ U x = b • x := by
  rw [(empty_band he).2.2]
  constructor
  · intro hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, heig, smul_comm]
  · intro hx
    refine mem_span_of_area_zero (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)) ?_
    have ht := area_map U e x
    rw [hU, one_mul, heig, hx, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc] at ht
    by_contra hne
    have hn : b * b = 1 := mul_right_cancel₀ hne (ht.trans (one_mul _).symm)
    apply hb
    nlinarith [sq_abs b, abs_nonneg b]

/-- A switch with no passive returns on one side uses the expanding line
at a source and the contracting line at a target. -/
theorem empty_directions {U : Op} (hU : U.det = 1) (ht : 2 < |Elliptic.tr U|) :
    ∃ (b : ℝ) (e f : Plane), 1 < |b| ∧ |b⁻¹| < 1 ∧ ‖e‖ = 1 ∧ ‖f‖ = 1 ∧
      zStar 1 e = e ∧ zStar 1 f = f ∧
      (∀ x, x ∈ line 1 e ↔ U x = b • x) ∧
      (∀ x, x ∈ line 1 f ↔ U x = b⁻¹ • x) := by
  obtain ⟨b, e, f, hb, _, he, hf, hu, hs, _⟩ := end_frame hU ht
  exact ⟨b, e, f, hb, root_small hb, he, hf, (empty_band he).1, (empty_band hf).1,
    empty_eigenline hU hb.ne' he hu, empty_eigenline hU (root_small hb).ne hf hs⟩

/-! ## Choices of signs and divisors -/

theorem zStar_neg (P : Op) (e : Plane) : zStar P (-e) = -zStar P e := by
  rw [zStar, map_neg, norm_neg, smul_neg]
  rfl

theorem axis_neg (P : Op) (e : Plane) : axis P (-e) = -axis P e := by
  rw [axis, zStar_neg, map_neg]
  rfl

/-- Reversing the chosen orientation of the limiting line does not alter
the actual line. -/
theorem line_neg (P : Op) (e : Plane) : line P (-e) = line P e := by
  rw [line, axis_neg, line]
  ext x
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by rw [neg_smul, smul_neg]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by rw [neg_smul, smul_neg, neg_neg]⟩

theorem perp_neg (P : Op) (e : Plane) : perp P (-e) = -perp P e := by
  rw [perp, axis_neg, map_neg, norm_neg, smul_neg, map_neg]
  rfl

theorem zStar_smul {r : ℝ} (hr : r ≠ 0) (P : Op) (e : Plane) :
    zStar (r • P) e = r⁻¹ • zStar P e := by
  rw [zStar, map_smulₛₗ, conj_trivial]
  change (‖r • (P†) e‖ ^ 2)⁻¹ • (r • (P†) e) = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_inv_rev,
    smul_smul, mul_assoc, zStar, smul_smul]
  have h : (r ^ 2)⁻¹ * r = r⁻¹ := by field_simp
  rw [h, mul_comm]

/-- All nonzero scalar normalizations, including the expanding sign
of a hyperbolic block, yield the same oriented generator. -/
theorem axis_smul {r : ℝ} (hr : r ≠ 0) (P : Op) (e : Plane) :
    axis (r • P) e = axis P e := by
  rw [axis, zStar_smul hr]
  change r • P (r⁻¹ • zStar P e) = _
  rw [map_smul, smul_inv_smul₀ hr]
  rfl

theorem line_smul {r : ℝ} (hr : r ≠ 0) (P : Op) (e : Plane) :
    line (r • P) e = line P e := by rw [line, axis_smul hr, line]

theorem perp_smul {r : ℝ} (hr : r ≠ 0) (P : Op) (e : Plane) :
    perp (r • P) e = perp P e := by rw [perp, axis_smul hr, perp]

theorem axis_scaled (hg : ∀ j, 1 ≤ g j) (F : ℕ → Op) (r n : ℕ) (e : Plane) :
    axis (segment (scaled F g) r n) e = axis (segment F r n) e := by
  rw [segment_scaled, axis_smul (inv_ne_zero (divisor_pos hg _ _).ne')]

end Kirchhoff.Cascade.Directions

end
