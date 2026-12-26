module

public import Kirchhoff.Dynamics.SmoothFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

/-!
# Smooth local characteristics

A simultaneous cutoff in an auxiliary scalar and the state allows us to
apply the complete-flow theorem to a vector field smooth on a neighborhood.
The local inverse lemma gives smoothness on an open neighborhood, using
openness of invertibility for the derivative.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Kirchhoff.Weights.Eikonal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend the germ of a smooth vector field and produce its smooth flow. -/
theorem exists_smooth_flow {F : E → E} {a : E} (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ F x) :
    ∃ (G : E → E) (Φ : E × ℝ → E), G =ᶠ[𝓝 a] F ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ Φ ∧
      (∀ x, Φ (x, 0) = x) ∧
      ∀ x t, HasDerivAt (fun r => Φ (x, r)) (G (Φ (x, t))) t := by
  have hnear : ∀ᶠ z in 𝓝 ((0 : ℝ), a), ContDiffAt ℝ ∞ F z.2 :=
    continuous_snd.continuousAt.eventually hf
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let χ : ContDiffBump ((0 : ℝ), a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let A : ℝ × E → E := fun z => χ z • F z.2
  have hA : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport χ
    · rw [χ.tsupport_eq] at hz
      have h : ContDiffAt ℝ ∞ F z.2 := hball hz
      exact χ.contDiffAt.smul (h.comp z contDiffAt_snd)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem hz] with y hy
      change y ∉ tsupport χ at hy
      simp only [A, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hs : HasCompactSupport A := χ.hasCompactSupport.smul_right
  obtain ⟨φ, hφ, hzero, hder, _, _⟩ := SmoothFlow.exists_flow_of_hasCompactSupport hA hs
  refine ⟨fun x => A (0,x), fun z => φ 0 z.1 z.2, ?_,
    hA.comp (contDiff_const.prodMk contDiff_id),
    hφ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd),
    hzero 0, hder 0⟩
  have ht : Tendsto (fun x : E => ((0 : ℝ),x)) (𝓝 a) (𝓝 (0,a)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [ht.eventually χ.eventuallyEq_one] with x hx
  change χ (0,x) = 1 at hx
  simp only [A, hx, one_smul]

/-- Smooth right inverse on a neighborhood of the image of a regular point
whose derivative is the identity. -/
theorem exists_smooth_inverse {f : E → E} {a : E} (hf : ContDiff ℝ ∞ f)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) a) :
    ∃ g : E → E, g (f a) = a ∧ ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ g y ∧ f (g y) = y := by
  let L := ContinuousLinearEquiv.refl ℝ E
  have ha : ContDiffAt ℝ ∞ f a := hf.contDiffAt
  have hL : HasFDerivAt f (L : E →L[ℝ] E) a := hd
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := ha.toOpenPartialHomeomorph f hL hn
  have hs : a ∈ e.source := ha.mem_toOpenPartialHomeomorph_source hL hn
  have ht : f a ∈ e.target := ha.image_mem_toOpenPartialHomeomorph_target hL hn
  have he : e.symm (f a) = a := e.left_inv hs
  have hi : (fderiv ℝ f a).IsInvertible := ⟨L, hL.fderiv.symm⟩
  have hu : ∀ᶠ x in 𝓝 a, (fderiv ℝ f x).IsInvertible :=
    (ha.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  have hv : Tendsto e.symm (𝓝 (f a)) (𝓝 a) := by
    have h := (e.continuousAt_symm ht).tendsto
    rw [he] at h
    exact h
  refine ⟨e.symm, he, ?_⟩
  filter_upwards [e.open_target.eventually_mem ht, hv.eventually hu] with y hy hbi
  obtain ⟨M,hM⟩ := hbi
  refine ⟨e.contDiffAt_symm (f₀' := M) hy ?_ hf.contDiffAt, e.right_inv hy⟩
  rw [hM]
  exact (hf.differentiable (by simp) _).hasFDerivAt

end Kirchhoff.Weights.Eikonal
