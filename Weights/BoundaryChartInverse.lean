module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Inverting a compactly supported family near the identity

The spatial derivative is close to the identity uniformly in space. This
gives a global inverse for each small parameter. The inverse function
theorem on the product of parameter space and physical space then gives
joint smoothness, including in the parameter variable.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.BoundaryChart

open Function Set Filter Metric
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : E → E → E} {K P : Set E}

private theorem spatial_diff (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (p : E) :
    ContDiff ℝ ∞ (Φ p) :=
  hΦ.comp (contDiff_const.prodMk contDiff_id)

private theorem spatial_derivative (hΦ : ContDiff ℝ ∞ (uncurry Φ)) :
    Continuous (fun z : E × E => fderiv ℝ (Φ z.1) z.2) := by
  have h : ContDiff ℝ ∞ (uncurry (fun z : E × E => Φ z.1)) :=
    hΦ.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact (h.fderiv (n := ∞) contDiff_snd (by simp)).continuous

variable [CompleteSpace E]

/-- The global inverse criterion is imposed on the spatial derivative only.
The derivative with respect to the parameter need not be small. -/
private theorem eventually_bijective (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (h₀ : Φ 0 = id) (hK : IsCompact K) (hs : ∀ p x, x ∉ K → Φ p x = x) :
    ∀ᶠ p in 𝓝 (0 : E), Bijective (Φ p) ∧ ∀ x, (fderiv ℝ (Φ p) x).IsInvertible := by
  let I := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ≥0, 0 < c ∧
      (Subsingleton E ∨ c < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹) := by
    rcases I.subsingleton_or_nnNorm_symm_pos with h | h
    · exact ⟨1, one_pos, Or.inl h⟩
    · exact ⟨_, half_pos (inv_pos.mpr h), Or.inr (NNReal.half_lt_self (inv_pos.mpr h).ne')⟩
  let B (p x : E) := ‖fderiv ℝ (Φ p) x - (I : E →L[ℝ] E)‖ < (c : ℝ) ∧
    (fderiv ℝ (Φ p) x).IsInvertible
  have hi (p x : E) (h : fderiv ℝ (Φ p) x = (I : E →L[ℝ] E)) : B p x := by
    dsimp [B]
    rw [h, sub_self, norm_zero]
    exact ⟨NNReal.coe_pos.mpr hc, ContinuousLinearMap.isInvertible_equiv⟩
  have hu : ∀ᶠ p in 𝓝 0, ∀ x ∈ K, B p x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hix := hi 0 x (by rw [h₀]; exact fderiv_id)
    have hA := (spatial_derivative hΦ).continuousAt (x := ((0 : E), x))
    have hC : ContinuousAt (fun z : E × E => ‖fderiv ℝ (Φ z.1) z.2 - (I : E →L[ℝ] E)‖)
        (0,x) := (hA.sub continuousAt_const).norm
    exact (hC.eventually (Iio_mem_nhds hix.1)).and (hA.eventually hix.2.eventually_nhds)
  filter_upwards [hu] with p hp
  have hB (x : E) : B p x := by
    by_cases hx : x ∈ K
    · exact hp x hx
    have h : Φ p =ᶠ[𝓝 x] id :=
      (hK.isClosed.isOpen_compl.eventually_mem hx).mono (hs p)
    apply hi
    rw [h.fderiv_eq]
    exact fderiv_id
  have ha : ApproximatesLinearOn (Φ p) (I : E →L[ℝ] E) univ c := by
    intro x hx y hy
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => (spatial_diff hΦ p).differentiable (by simp) z)
      (fun z _ => (hB z).1.le) hy hx
  exact ⟨⟨injOn_univ.mp (ha.injOn hsmall), ha.surjective hsmall⟩, fun x => (hB x).2⟩

omit [CompleteSpace E] in
/-- The derivative of the total map is block triangular, with the identity
on the first diagonal block and the spatial derivative on the second. -/
private theorem joint_deriv (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (p x : E)
    (h : (fderiv ℝ (Φ p) x).IsInvertible) :
    ∃ A : (E × E) ≃L[ℝ] (E × E),
      HasFDerivAt (fun z : E × E => (z.1, Φ z.1 z.2))
        A.toContinuousLinearMap (p,x) := by
  let D := fderiv ℝ (uncurry Φ) (p,x)
  have hD : HasFDerivAt (uncurry Φ) D (p,x) :=
    (hΦ.differentiable (by simp) _).hasFDerivAt
  obtain ⟨B,hB⟩ := h
  have hr : (B : E →L[ℝ] E) = D.comp (ContinuousLinearMap.inr ℝ E E) :=
    hB.trans (hD.comp x (hasFDerivAt_prodMk_right p x)).fderiv
  let C := D.comp (ContinuousLinearMap.inl ℝ E E)
  let A := (ContinuousLinearEquiv.refl ℝ E).skewProd B C
  have he : A.toContinuousLinearMap = (ContinuousLinearMap.fst ℝ E E).prod D := by
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    change (a, (B : E →L[ℝ] E) b + D (a,0)) = (a, D (a,b))
    rw [hr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  refine ⟨A, ?_⟩
  rw [he]
  exact hasFDerivAt_fst.prodMk hD

private theorem smooth_inverse (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hP : IsOpen P) (h : ∀ p ∈ P, Bijective (Φ p) ∧ ∀ x, (fderiv ℝ (Φ p) x).IsInvertible) :
    ContDiffOn ℝ ∞ (fun z : E × E => invFun (Φ z.1) z.2) (P ×ˢ univ) := by
  let F (z : E × E) := (z.1, Φ z.1 z.2)
  let G (z : E × E) := (z.1, invFun (Φ z.1) z.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hΦ
  rintro ⟨p,y⟩ ⟨hp,-⟩
  obtain ⟨x,rfl⟩ := (h p hp).1.surjective y
  obtain ⟨A,hA⟩ := joint_deriv hΦ p x ((h p hp).2 x)
  have hleft : ∀ᶠ z in 𝓝 (p,x), G (F z) = z := by
    filter_upwards [continuousAt_fst.eventually (hP.eventually_mem hp)] with z hz
    exact Prod.ext rfl (leftInverse_invFun (h z.1 hz).1.injective z.2)
  have hs : ContDiffAt ℝ ∞ F (p,x) := hF.contDiffAt
  have hg : ContDiffAt ℝ ∞ G (F (p,x)) :=
    (hs.to_localInverse hA (by simp)).congr_of_eventuallyEq
      ((hs.hasStrictFDerivAt hA (by simp)).localInverse_unique hleft)
  exact hg.snd.contDiffWithinAt

/-- One open parameter ball on which all maps have a jointly smooth
global inverse. The compact set is independent of the parameter. -/
theorem inverse_ball (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (h₀ : Φ 0 = id) (hK : IsCompact K) (hs : ∀ p x, x ∉ K → Φ p x = x) :
    ∃ r : ℝ, 0 < r ∧ ∃ Ψ : E → E → E,
      ContDiffOn ℝ ∞ (uncurry Ψ) (ball 0 r ×ˢ univ) ∧
      (∀ p ∈ ball (0 : E) r, LeftInverse (Ψ p) (Φ p)) ∧
      (∀ p ∈ ball (0 : E) r, RightInverse (Ψ p) (Φ p)) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_bijective hΦ h₀ hK hs)
  exact ⟨r, hr, fun p => invFun (Φ p), smooth_inverse hΦ isOpen_ball h,
    fun p hp => leftInverse_invFun (h p hp).1.injective,
    fun p hp => rightInverse_invFun (h p hp).1.surjective⟩

end Kirchhoff.Weights.Domains.BoundaryChart
