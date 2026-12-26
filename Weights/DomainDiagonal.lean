module

public import Weights.DomainCoordinate
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# The diagonal term in the normal-coordinate transport equation

The factor from the logarithm chart is included at the diagonal. Thus
the product of its Hessian with the cometric has trace twice the dimension.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {a x : Space d}

private theorem coordinate_repr (w : Space d) :
    w = ∑ j, w j • dir j := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hc (j : Fin d) : ⟪e j,w⟫ = w j := by
    simp [e, EuclideanSpace.inner_single_left]
  have he := (e.sum_repr' w).symm
  simp only [hc] at he
  simpa only [e, EuclideanSpace.basisFun_apply, dir] using he

theorem expression_trace (hs : ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫)
    (b : Space d → Space d) (f : Space d → ℝ) :
    expression G b f x =
      -(∑ i, fderiv ℝ (partialD i f) x (G x (dir i))) -
        ∑ i, b x i * partialD i f x := by
  have hsym (i j : Fin d) : G x (dir i) j = G x (dir j) i := by
    simpa [dir, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
      using hs (dir i) (dir j)
  have he (i : Fin d) : fderiv ℝ (partialD i f) x (G x (dir i)) =
      ∑ j, G x (dir j) i * partialD j (partialD i f) x := by
    rw [coordinate_repr (G x (dir i)), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hsym]
    rfl
  simp_rw [he]
  rfl

private theorem derivative_quadratic {L : Space d → Space d}
    (hL : ContDiffAt ℝ ∞ L x) (h0 : L x = 0)
    (P : Space d →L[ℝ] Space d)
    (hs : ∀ u v, ⟪P u,v⟫ = ⟪u,P v⟫)
    (hP : ∀ w, fderiv ℝ L x (P w) = w) (i : Fin d) :
    fderiv ℝ (partialD i (fun y => ⟪P (L y),L y⟫)) x (P (dir i)) = 2 := by
  let F : Space d → Space d := fun y => fderiv ℝ L y (dir i)
  have hd := hL.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ F x :=
    ((hL.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have he : partialD i (fun y => ⟪P (L y),L y⟫) =ᶠ[𝓝 x]
      (fun y => 2 * ⟪P (L y),F y⟫) := by
    have hevt : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 L y :=
      (hL.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
    filter_upwards [hevt] with y hy
    have hdy := hy.differentiableAt (by simp)
    have hp : HasFDerivAt (fun t => P (L t)) (P.comp (fderiv ℝ L y)) y :=
      P.hasFDerivAt.comp y hdy.hasFDerivAt
    rw [partialD, fderiv_inner_apply ℝ hp.differentiableAt hdy, hp.fderiv]
    change ⟪P (L y),F y⟫ + ⟪P (F y), L y⟫ = _
    rw [hs (F y) (L y), real_inner_comm (F y), two_mul]
  have hp : HasFDerivAt (fun t => P (L t)) (P.comp (fderiv ℝ L x)) x :=
    P.hasFDerivAt.comp x hd.hasFDerivAt
  have hi : Function.Injective P := Function.LeftInverse.injective hP
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp
    (show Function.Injective P.toLinearMap from hi)) (dir i)
  have heq : P (F x) = dir i := by
    change P (fderiv ℝ L x (dir i)) = dir i
    change P w = dir i at hw
    rw [← hw, hP]
  rw [he.fderiv_eq, fderiv_const_mul (hp.differentiableAt.inner ℝ hf)]
  change 2 * fderiv ℝ (fun y => ⟪P (L y),F y⟫) x (P (dir i)) = _
  rw [fderiv_inner_apply ℝ hp.differentiableAt hf, hp.fderiv]
  change 2 * (⟪P (L x),_⟫ + ⟪P (fderiv ℝ L x (P (dir i))), F x⟫) = _
  rw [h0, map_zero, inner_zero_left, zero_add, hP, hs, heq]
  simp [dir]

namespace Radial

variable (R : Radial G V a)

theorem smooth_log_slice {z : Space d × Space d} (hz : z ∈ R.D) :
    ContDiffAt ℝ ∞ (fun y => R.log (z.1,y)) z.2 :=
  (R.smooth_log.contDiffAt (R.open_D.mem_nhds hz)).comp z.2
    (f := fun y => (z.1,y)) (contDiffAt_const.prodMk contDiffAt_id)

theorem dy_q_diag (hx : (x,x) ∈ R.D) (i : Fin d) : dy i R.q (x,x) = 0 := by
  have hl : DifferentiableAt ℝ (fun y => R.log (x,y)) x :=
    (R.smooth_log_slice hx).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun y => G x (R.log (x,y))) x :=
    (G x).differentiableAt.comp x hl
  change fderiv ℝ (fun y => ⟪G x (R.log (x,y)), R.log (x,y)⟫) x (dir i) = _
  rw [fderiv_inner_apply ℝ hg hl]
  simp [R.log_diag x hx]

theorem applyY_diag (b : Space d → Space d) (hx : (x,x) ∈ R.D)
    (hs : ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫) :
    applyY G b R.q (x,x) = -2 * (d : ℝ) := by
  have hd (w : Space d) : fderiv ℝ (fun y => R.log (x,y)) x (G x w) = w :=
    (slice_fderiv ((R.smooth_log.contDiffAt
      (R.open_D.mem_nhds hx)).differentiableAt (by simp)) _).trans (R.d_log_diag x hx w)
  have h₂ (i : Fin d) :
      fderiv ℝ (partialD i (fun y => R.q (x,y))) x (G x (dir i)) = 2 :=
    derivative_quadratic (R.smooth_log_slice hx) (R.log_diag x hx) (G x) hs hd i
  have h₁ (i : Fin d) : partialD i (fun y => R.q (x,y)) x = 0 := R.dy_q_diag hx i
  change expression G b (fun y => R.q (x,y)) x = _
  rw [expression_trace hs]
  simp [h₁, h₂]
  ring

end Radial

end Kirchhoff.Weights.Domains.Chart
