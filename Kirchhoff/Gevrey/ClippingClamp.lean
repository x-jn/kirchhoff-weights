module

public import Kirchhoff.Gevrey.ClippingFixed

@[expose] public section

/-!
# A uniform projection margin on the entire trial box

Cap the transverse displacement of the boundary direction by a fixed
positive radius. The update can use arbitrary normalized transfer
products before passing to a fixed point. The cap is exactly the identity
once the transverse displacement lies in the prescribed ball.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Trial
open scoped RealInnerProductSpace InnerProduct

local instance : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {χ b R q : ℝ} {e v : Plane} {P : Op}

/-- Common factor for radial contraction, including at zero. -/
def factor (R q : ℝ) : ℝ := R / max R q

theorem factor_pos (hR : 0 < R) (q : ℝ) : 0 < factor R q :=
  div_pos hR (hR.trans_le (le_max_left _ _))

theorem factor_le (hR : 0 < R) (q : ℝ) : factor R q ≤ 1 :=
  (div_le_one (hR.trans_le (le_max_left _ _))).mpr (le_max_left _ _)

theorem factor_mul_le (hR : 0 < R) (q : ℝ) : factor R q * q ≤ R := by
  have hm := hR.trans_le (le_max_left R q)
  exact (mul_le_mul_of_nonneg_left (le_max_right R q) (factor_pos hR q).le).trans_eq
    (div_mul_cancel₀ _ hm.ne')

theorem factor_one (hR : 0 < R) (hq : q ≤ R) : factor R q = 1 := by
  rw [factor, max_eq_left hq, div_self hR.ne']

theorem continuous_factor {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hR : 0 < R) (hf : Continuous f) : Continuous fun x => factor R (f x) :=
  continuous_const.div (continuous_const.max hf)
    (fun x => (hR.trans_le (le_max_left R (f x))).ne')

def cap (χ : ℝ) (v : Plane) : Plane := factor χ ‖v‖ • v

theorem cap_bound (hχ : 0 < χ) (v : Plane) : ‖cap χ v‖ ≤ χ := by
  rw [cap, norm_smul, Real.norm_of_nonneg (factor_pos hχ _).le]
  exact factor_mul_le hχ _

theorem cap_eq (hχ : 0 < χ) (hv : ‖v‖ ≤ χ) : cap χ v = v := by
  rw [cap, factor_one hχ hv, one_smul]

/-- The capped shear is used only to form the external row. -/
def clampedShear (χ b : ℝ) (P : Op) (e : Plane) : Op :=
  1 + (innerSL ℝ e).smulRight (cap χ (heading b P e - e))

theorem clampedShear_apply (χ b : ℝ) (P : Op) (e x : Plane) :
    clampedShear χ b P e x = x + ⟪e, x⟫ • cap χ (heading b P e - e) := rfl

theorem cap_perp (he : ‖e‖ = 1) (χ b : ℝ) (P : Op) :
    ⟪e, cap χ (heading b P e - e)⟫ = 0 := by
  rw [cap, real_inner_smul_right, inner_sub_right, projected he, real_inner_self_eq_norm_sq,
    he, one_pow, sub_self, mul_zero]

theorem clampedShear_det (he : ‖e‖ = 1) (χ b : ℝ) (P : Op) :
    (clampedShear χ b P e).det = 1 := by
  have harea (x : Plane) : orient.areaForm x (J e) = ⟪e, x⟫ := by
    rw [← orient.inner_rightAngleRotation_left]
    exact (J.inner_map_map x e).trans (real_inner_comm e x)
  have hJ : ⟪e, J e⟫ = 0 := by
    rw [real_inner_comm]
    exact orient.inner_rightAngleRotation_self _
  have h := area_map (clampedShear χ b P e) e (J e)
  rw [clampedShear_apply, clampedShear_apply, hJ, zero_smul, add_zero, harea, harea,
    inner_add_right, real_inner_smul_right, cap_perp he, real_inner_self_eq_norm_sq, he,
    one_pow, mul_zero, add_zero, mul_one] at h
  exact h.symm

theorem clampedShear_pull (he : ‖e‖ = 1) (χ b : ℝ) (P : Op) :
    ((clampedShear χ b P e)†) e = e := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, clampedShear_apply, inner_add_right,
    real_inner_smul_right, cap_perp he, mul_zero, add_zero]

theorem clampedShear_axis (he : ‖e‖ = 1) (χ b : ℝ) (P : Op) :
    axis (clampedShear χ b P e) e = e + cap χ (heading b P e - e) := by
  rw [axis, zStar, clampedShear_pull he, he, one_pow, inv_one, one_smul, clampedShear_apply,
    real_inner_self_eq_norm_sq, he, one_pow, one_smul]

theorem clampedShear_eq (hχ : 0 < χ) (hv : ‖heading b P e - e‖ ≤ χ) :
    clampedShear χ b P e = shear b P e := by
  rw [clampedShear, cap_eq hχ hv, shear]

theorem continuous_clampedShear {X : Type*} [TopologicalSpace X] {Q : X → Op}
    (hχ : 0 < χ) (hb : 0 < b) (hQ : Continuous Q) (e : Plane) :
    Continuous fun x => clampedShear χ b (Q x) e := by
  have hv : Continuous fun x => heading b (Q x) e - e :=
    (continuous_heading hb hQ continuous_const).sub continuous_const
  have hw : Continuous fun x => cap χ (heading b (Q x) e - e) :=
    (continuous_factor hχ hv.norm).smul hv
  have h := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane Plane).continuous
  exact continuous_const.add ((h.comp (continuous_const (y := innerSL ℝ e))).clm_apply hw)

variable {A : ℕ → Transfer} {d : ℕ → ℝ} {o t : ℕ}

def clampedRow (χ b : ℝ) (A : ℕ → Transfer) (d : ℕ → ℝ) (o t : ℕ) (e : Plane) :
    Pair →L[ℝ] ℝ :=
  normal (clampedShear χ b (bandBlock A d o t) e) e

theorem clampedRow_le (he : ‖e‖ = 1) (χ b : ℝ) (A : ℕ → Transfer) (d : ℕ → ℝ)
    (o t : ℕ) (v : Pair) : ‖clampedRow χ b A d o t e v‖ ≤ ‖v‖ :=
  normal_le (clampedShear_det he _ _ _) he v

theorem clampedRow_norm (he : ‖e‖ = 1) (χ b : ℝ) (A : ℕ → Transfer) (d : ℕ → ℝ)
    (o t : ℕ) : ‖clampedRow χ b A d o t e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact clampedRow_le he _ _ _ _ _ _ _

theorem clampedRow_close (hχ : 0 < χ) (he : ‖e‖ = 1) (b : ℝ) (A : ℕ → Transfer)
    (d : ℕ → ℝ) (o t : ℕ) :
    ‖clampedRow χ b A d o t e - normal 1 e‖ ≤ 2 * χ := by
  have h := normal_close (clampedShear_det he χ b (bandBlock A d o t)) he
  rw [clampedShear_axis he, add_sub_cancel_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (cap_bound hχ _) (by norm_num))

theorem clampedRow_eq (hχ : 0 < χ) (hv : ‖heading b (bandBlock A d o t) e - e‖ ≤ χ) :
    clampedRow χ b A d o t e = row b A d o t e := by
  rw [clampedRow, clampedShear_eq hχ hv, row]

theorem continuousOn_clampedRow {X : Type*} [TopologicalSpace X] {U : Set X}
    {C : X → ℕ → Transfer} {u : X → ℕ → ℝ}
    (hχ : 0 < χ) (hb : 0 < b) (he : ‖e‖ = 1)
    (hC : ∀ k, ContinuousOn (fun x => (C x k).toContinuousLinearMap) U)
    (hw : ∀ k, ContinuousOn (fun x => u x k) U) (hg : ∀ x ∈ U, ∀ k, 1 ≤ u x k)
    (o t : ℕ) : ContinuousOn (fun x => clampedRow χ b (C x) (u x) o t e) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : Continuous (fun x : U =>
      perp (clampedShear χ b (bandBlock (C x.val) (u x.val) o t) e) e) :=
    continuous_perp
      (continuous_clampedShear hχ hb (continuousOn_bandBlock hC hw hg o t).domRestrict e)
      continuous_const (fun _ => pull_ne_zero (clampedShear_det he _ _ _) he)
  have hs : Continuous (fun _ : U => asPair.symm.toContinuousLinearMap) := continuous_const
  exact (continuous_const (y := (1/2 : ℝ))).smul (h.clm_comp hs)

variable {N K : ℕ} {w : ℕ → ℕ} {T : ℕ → Mode N → Transfer}
  {g : Node N w → Mode N → ℕ → ℝ} {z : Node N w → Mode N → Plane} {c : Table N w Pair}

def clampedBoundary (χ b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (s : Node N w) (i : Mode N) (v : Plane) :
    Pair →L[ℝ] ℝ :=
  clampedRow χ b (fun j => T j i) (g s i) (outerStamp K s i) (stamp s) v

def ClampedSelected (χ b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (z : Node N w → Mode N → Plane)
    (c : Table N w Pair) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) → clampedBoundary χ b K T g s i (z s i) (c s i) = 0

theorem clampedBoundary_le (he : ‖e‖ = 1) (χ b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (s : Node N w) (i : Mode N) (v : Pair) :
    ‖clampedBoundary χ b K T g s i e v‖ ≤ ‖v‖ :=
  clampedRow_le he _ _ _ _ _ _ _

theorem clampedBoundary_close (hχ : 0 < χ) (he : ‖e‖ = 1) (b : ℝ) (K : ℕ)
    (T : ℕ → Mode N → Transfer) (g : Node N w → Mode N → ℕ → ℝ) (s : Node N w) (i : Mode N) :
    ‖clampedBoundary χ b K T g s i e - normal 1 e‖ ≤ 2 * χ :=
  clampedRow_close hχ he _ _ _ _ _

theorem continuousOn_clampedBoundary {X : Type*} [TopologicalSpace X] {U : Set X}
    {T : X → ℕ → Mode N → Transfer} {g : X → Node N w → Mode N → ℕ → ℝ}
    (hχ : 0 < χ) (hb : 0 < b)
    (hT : ∀ k i, ContinuousOn (fun x => (T x k i).toContinuousLinearMap) U)
    (hw : ∀ s i k, ContinuousOn (fun x => g x s i k) U)
    (hg : ∀ x ∈ U, ∀ s i k, 1 ≤ g x s i k)
    (K : ℕ) (s : Node N w) (i : Mode N) {v : Plane} (hv : ‖v‖ = 1) :
    ContinuousOn (fun x => clampedBoundary χ b K (T x) (g x) s i v) U :=
  continuousOn_clampedRow (C := fun x j => T x j i) (u := fun x => g x s i)
    hχ hb hv (fun j => hT j i) (hw s i) (fun x hx => hg x hx s i) _ _

/-- Test for removal of the shear cap. It is imposed only on external
endpoints and can be checked after the fixed point has been obtained. -/
def WithinClamp (χ b : ℝ) (K : ℕ) (T : ℕ → Mode N → Transfer)
    (g : Node N w → Mode N → ℕ → ℝ) (z : Node N w → Mode N → Plane) : Prop :=
  ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
    i.val ∉ supportAt (chart s) →
      ‖heading b (bandBlock (fun j => T j i) (g s i) (outerStamp K s i) (stamp s))
        (z s i) - z s i‖ ≤ χ

theorem WithinClamp.of_defect (hχ : 0 < χ) (hb : 0 < b) (hb' : b ≤ 1)
    (he : ∀ s i, ‖z s i‖ = 1)
    (hd : ∀ s, Endpoint s → ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      i.val ∉ supportAt (chart s) → spanLength (outerStamp K s i) (stamp s) ≠ 0 →
      ‖defect (bandBlock (fun j => T j i) (g s i) (outerStamp K s i) (stamp s))
        (z s i)‖ ≤ χ * b) : WithinClamp χ b K T g z := by
  intro s hs i ha hx
  by_cases h : spanLength (outerStamp K s i) (stamp s) = 0
  · rw [bandBlock, h, block_zero, empty_heading hb hb' (he s i), sub_self, norm_zero]
    exact hχ.le
  exact (heading_bound hb _ _).trans ((div_le_iff₀ hb).mpr (hd _ hs _ ha hx h))

theorem ClampedSelected.toSelected (hs : ClampedSelected χ b K T g z c)
    (hχ : 0 < χ) (h : WithinClamp χ b K T g z) :
    Clipping.Selected b K T g z c := by
  intro s he i ha hp
  have hr := hs s he i ha hp
  rw [clampedBoundary, clampedRow_eq hχ (h s he i ha hp)] at hr
  exact hr

end Kirchhoff.Cascade.Clipping
