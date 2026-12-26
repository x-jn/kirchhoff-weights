module

public import Kirchhoff.Gevrey.ClippingTrial

@[expose] public section

/-!
# Stability in the original phase-pair coordinates

Continuity is for a fixed integer schedule. All divisors can vary with
the trial. The two-trial estimates cost one factor of the number of steps
for the matrix and divisor changes, and no such factor for the difference
of the stored endpoints.
-/

noncomputable section

namespace Kirchhoff.Cascade.Clipping

open Directions Products
open Trial (Transfer inward spanLength normal bandProduct move)
open scoped RealInnerProductSpace InnerProduct Topology

variable {A B : ℕ → Transfer} {g d : ℕ → ℝ} {o t r : ℕ}
  {b K ε η : ℝ} {e : Plane} {v u : Pair}

section Continuity

variable {X : Type*} [TopologicalSpace X] {U : Set X} {C : X → ℕ → Transfer}
  {w : X → ℕ → ℝ} {f : X → Pair}

theorem continuousOn_bandBlock
    (hC : ∀ k, ContinuousOn (fun x => (C x k).toContinuousLinearMap) U)
    (hw : ∀ k, ContinuousOn (fun x => w x k) U) (hg : ∀ x ∈ U, ∀ k, 1 ≤ w x k)
    (o t : ℕ) : ContinuousOn (fun x => bandBlock (C x) (w x) o t) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_block (A := fun x : U => inward (C x.val) o t) (w := fun x : U => w x.val)
    (Trial.inward_continuous (B := fun x : U => C x.val) (fun k => (hC k).domRestrict) o t)
    (fun k => (hw k).domRestrict) (fun x => hg x.val x.property) _

theorem continuousOn_row (hb : 0 < b) (he : ‖e‖ = 1)
    (hC : ∀ k, ContinuousOn (fun x => (C x k).toContinuousLinearMap) U)
    (hw : ∀ k, ContinuousOn (fun x => w x k) U) (hg : ∀ x ∈ U, ∀ k, 1 ≤ w x k)
    (o t : ℕ) : ContinuousOn (fun x => row b (C x) (w x) o t e) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : Continuous (fun x : U =>
      perp (shear b (bandBlock (C x.val) (w x.val) o t) e) e) :=
    continuous_row hb (continuousOn_bandBlock hC hw hg o t).domRestrict
      continuous_const (fun _ => he)
  have hs : Continuous (fun _ : U => asPair.symm.toContinuousLinearMap) := continuous_const
  exact (continuous_const (y := (1/2 : ℝ))).smul (h.clm_comp hs)

theorem continuousOn_forecast {P : X → Op} (hb : 0 < b) (hP : ContinuousOn P U)
    (hf : ContinuousOn f U) (e : Plane) :
    ContinuousOn (fun x => forecast b (P x) e (f x)) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hi : Continuous fun x : U => ⟪e, asPair.symm (f x.val)⟫ :=
    continuous_const.inner (asPair.symm.continuous.comp hf.domRestrict)
  exact asPair.continuous.comp (hi.smul
    (hP.domRestrict.clm_apply (continuous_z hb hP.domRestrict continuous_const)))

theorem continuousOn_propagate (hb : 0 < b)
    (hC : ∀ k, ContinuousOn (fun x => (C x k).toContinuousLinearMap) U)
    (hC' : ∀ k, ContinuousOn (fun x => (C x k).symm.toContinuousLinearMap) U)
    (hw : ∀ k, ContinuousOn (fun x => w x k) U) (hg : ∀ x ∈ U, ∀ k, 1 ≤ w x k)
    (hf : ContinuousOn f U) (o t : ℕ) (e : Plane) (r : ℕ) :
    ContinuousOn (fun x => propagate b (C x) (w x) o t e (f x) r) U := by
  unfold propagate
  by_cases h : away o t r
  · simp only [ite_eq_left h]
    exact Trial.move_continuousOn hC hC'
      (continuousOn_forecast hb (continuousOn_bandBlock hC hw hg o t) hf e) _ _
  · simp only [ite_eq_right h]
    exact Trial.move_continuousOn hC hC' hf _ _

end Continuity

theorem inward_diff (h : ∀ j, min o t ≤ j → j < max o t →
    ‖(A j).toContinuousLinearMap - (B j).toContinuousLinearMap‖ ≤ ε)
    (k : ℕ) (hk : k < spanLength o t) :
    ‖inward A o t k - inward B o t k‖ ≤ 2 * ε := by
  have hf (a j : ℕ) (hl : min o t ≤ a+j) (hr : a+j < max o t) :
      ‖Trial.factors A a j - Trial.factors B a j‖ ≤ 2 * ε := by
    rw [Trial.factors, Trial.factors, ← map_sub]
    exact (ofPairOp_bound _).trans (mul_le_mul_of_nonneg_left (h _ hl hr) (by norm_num))
  unfold spanLength at hk
  by_cases ho : o ≤ t
  · rw [inward, inward, ite_eq_left ho, ite_eq_left ho]
    exact hf _ _ (by omega) (by omega)
  · rw [inward, inward, ite_eq_right ho, ite_eq_right ho, reversed, reversed,
      norm_adjugate_sub]
    exact hf _ _ (by omega) (by omega)

theorem Close.of_transfers (hg : ∀ j, 1 ≤ g j) (hd : ∀ j, 1 ≤ d j)
    (hA : ∀ i j, i+j ≤ spanLength o t → ‖segment (scaled (inward A o t) g) i j‖ ≤ K)
    (hB : ∀ i j, i+j ≤ spanLength o t → ‖segment (scaled (inward B o t) d) i j‖ ≤ K)
    (h : ∀ j, min o t ≤ j → j < max o t →
      ‖(A j).toContinuousLinearMap - (B j).toContinuousLinearMap‖ ≤ ε)
    (hw : ∀ j < spanLength o t, ‖g j - d j‖ ≤ η) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    Close (inward A o t) (inward B o t) g d (spanLength o t) K (2 * ε) η :=
  ⟨hg, hd, hA, hB, inward_diff h, hw, by positivity, hη⟩

theorem normal_diff (P Q : Op) (e : Plane) :
    ‖normal P e - normal Q e‖ ≤ ‖perp P e - perp Q e‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  change ‖normal P e z - normal Q e z‖ ≤ _
  rw [Trial.normal_apply, Trial.normal_apply, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hv := (perp P e - perp Q e).le_opNorm (asPair.symm z)
  exact (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left (asPair_symm_bound z) (norm_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

namespace Close

variable (h : Close (inward A o t) (inward B o t) g d (spanLength o t) K ε η)

include h

theorem row_diff (hb : 0 < b) (he : ‖e‖ = 1) :
    ‖row b A g o t e - row b B d o t e‖ ≤
      headingConst b K * (spanLength o t * matrixError K ε η) :=
  (normal_diff _ _ _).trans (h.perp_diff hb he)

theorem row_residual (hb : 0 < b) (he : ‖e‖ = 1)
    (hv : row b A g o t e v = 0) (hu : row b B d o t e u = 0) :
    ‖row b A g o t e (v-u)‖ ≤
      headingConst b K * (spanLength o t * matrixError K ε η) * ‖u‖ := by
  have hr := (row b A g o t e - row b B d o t e).le_opNorm u
  change ‖row b A g o t e u - row b B d o t e u‖ ≤ _ at hr
  rw [hu, sub_zero] at hr
  rw [map_sub, hv, zero_sub, norm_neg]
  exact hr.trans (mul_le_mul_of_nonneg_right (h.row_diff hb he) (norm_nonneg _))

theorem propagate_diff (hb : 0 < b) (hbK : b ≤ K) (he : ‖e‖ = 1)
    (hA : ∀ j, (A j).toContinuousLinearMap.det = 1)
    (hB : ∀ j, (B j).toContinuousLinearMap.det = 1)
    (hr : r ∈ Set.uIcc t o) (v u : Pair) :
    ‖propagate b A g o t e v r - propagate b B d o t e u r‖ ≤
      2 * (K / b * ‖v-u‖ + ‖u‖ * (spanLength o t * valueError b K ε η)) := by
  have ha := asPair_bound (asPair.symm
    (propagate b A g o t e v r - propagate b B d o t e u r))
  rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, propagate_band hA h.hg hr,
    propagate_band hB h.hd hr] at ha
  refine (ha.trans (h.fill_diff hb hbK he (coord_le hr) _ _)).trans ?_
  have hK := h.nonneg
  have hv := h.valueError_nonneg hb
  rw [← map_sub]
  exact (add_le_add (mul_le_mul_of_nonneg_left (asPair_symm_bound (v-u)) (by positivity : 0 ≤ K/b))
    (mul_le_mul_of_nonneg_right (asPair_symm_bound u)
      (by positivity : 0 ≤ (spanLength o t : ℝ) * valueError b K ε η))).trans_eq (by ring)

end Close

/-- Scaling the two step errors by a common trial difference. -/
theorem matrixError_scale (K ε η D : ℝ) :
    matrixError K (ε*D) (η*D) = matrixError K ε η * D := by
  unfold matrixError
  ring

theorem valueError_scale (b K ε η D : ℝ) :
    valueError b K (ε*D) (η*D) = valueError b K ε η * D := by
  rw [valueError, matrixError_scale, valueError]
  ring

end Kirchhoff.Cascade.Clipping
