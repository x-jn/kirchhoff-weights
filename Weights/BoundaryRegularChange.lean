module

public import Weights.BoundaryRegularChart
public import Weights.BoundaryRegularMultiplier
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Smooth changes of variables and the coefficients of the pulled-back form
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d}

/-- The absolute Jacobian of a smooth ambient change of variables. -/
def jac (φ : Space d → Space d) (x : Space d) :=
  |(fderiv ℝ φ x).det|

/-- Matrix of the differential, with the differentiation index first. -/
def dx (φ : Space d → Space d) (i j : Fin d) (x : Space d) :=
  (fderiv ℝ φ x (dir i)) j

theorem expand_coord (v : Space d) : ∑ i, v i • dir i = v := by
  simpa [dir] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

theorem expand_linear (A : Space d →L[ℝ] ℝ) (v : Space d) :
    A v = ∑ i, v i * A (dir i) := by
  conv_lhs => rw [← expand_coord v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem partialD_comp {f : Space d → ℝ} {φ : Space d → Space d} {x : Space d}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) (i : Fin d) :
    partialD i (f ∘ φ) x = ∑ j, dx φ i j x * partialD j f (φ x) := by
  unfold partialD dx
  rw [fderiv_comp x hf hφ]
  exact expand_linear (fderiv ℝ f (φ x)) (fderiv ℝ φ x (dir i))

/-- The two-sided condition is imposed on the geometric map alone. -/
structure Change (Ω : Set (Space d)) where
  φ : Space d → Space d
  ψ : Space d → Space d
  smooth : ContDiff ℝ ∞ φ
  smoothInv : ContDiff ℝ ∞ ψ
  left : Function.LeftInverse ψ φ
  right : Function.RightInverse ψ φ
  maps : MapsTo φ Ω Ω
  mapsInv : MapsTo ψ Ω Ω

namespace Change

variable (c : Change Ω)

def symm : Change Ω where
  φ := c.ψ
  ψ := c.φ
  smooth := c.smoothInv
  smoothInv := c.smooth
  left := c.right
  right := c.left
  maps := c.mapsInv
  mapsInv := c.maps

@[simp] theorem symm_symm : c.symm.symm = c := rfl

@[simp] theorem image : c.φ '' Ω = Ω := by
  refine Subset.antisymm c.maps.image_subset fun x hx => ?_
  exact ⟨c.ψ x, c.mapsInv hx, c.right x⟩

theorem det_mul (x : Space d) :
    (fderiv ℝ c.ψ (c.φ x)).det * (fderiv ℝ c.φ x).det = 1 := by
  have h := fderiv_comp x (c.smoothInv.differentiable (by simp) (c.φ x))
    (c.smooth.differentiable (by simp) x)
  rw [c.left.comp_eq_id, fderiv_id] at h
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_comp]
  change ((fderiv ℝ c.ψ (c.φ x)).comp (fderiv ℝ c.φ x)).det = 1
  rw [← h]
  exact LinearMap.det_id

theorem det_ne (x : Space d) : (fderiv ℝ c.φ x).det ≠ 0 := by
  intro h
  have h' := c.det_mul x
  rw [h, mul_zero] at h'
  exact zero_ne_one h'

theorem jac_mul (x : Space d) : jac c.ψ (c.φ x) * jac c.φ x = 1 := by
  unfold jac
  rw [← abs_mul, c.det_mul, abs_one]

end Change

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

theorem smooth_det {L : E → Space d →L[ℝ] Space d} (h : ContDiffOn ℝ ∞ L P) :
    ContDiffOn ℝ ∞ (fun p => (L p).det) P := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hc (i j : Fin d) : ContDiffOn ℝ ∞
      (fun p => (LinearMap.toMatrix e e (L p).toLinearMap) i j) P := by
    simp only [LinearMap.toMatrix_apply]
    exact (e.coord i).toContinuousLinearMap.contDiff.contDiffOn.comp
      (h.clm_apply contDiffOn_const) (mapsTo_univ _ _)
  simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e, Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hc (σ i) i)

theorem smooth_jac {φ : Space d → Space d} (h : ContDiff ℝ ∞ φ)
    (hne : ∀ x, (fderiv ℝ φ x).det ≠ 0) : ContDiff ℝ ∞ (jac φ) := by
  have h' := smooth_det ((h.fderiv_right (m := ∞) (by simp)).contDiffOn
    (s := univ))
  rw [← contDiffOn_univ]
  have hs := (h'.pow 2).sqrt (fun x _ => pow_ne_zero _ (hne x))
  simp only [Real.sqrt_sq_eq_abs] at hs
  exact hs

theorem smooth_dx {φ : Space d → Space d} (h : ContDiff ℝ ∞ φ) (i j : Fin d) :
    ContDiff ℝ ∞ (dx φ i j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    ((h.fderiv_right (by simp)).clm_apply contDiff_const)

variable {Φ : E → Space d → Space d}

theorem smooth_slice (h : ContDiffOn ℝ ∞ (Function.uncurry Φ) (P ×ˢ univ))
    {p : E} (hp : p ∈ P) : ContDiff ℝ ∞ (Φ p) := by
  rw [← contDiffOn_univ]
  exact h.comp (contDiff_prodMk_right p).contDiffOn (fun _ _ => ⟨hp, mem_univ _⟩)

/-- The spatial Jacobian of a joint family, with parameters held fixed. -/
theorem smooth_spatial_differential (hP : IsOpen P)
    (h : ContDiffOn ℝ ∞ (Function.uncurry Φ) (P ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : E × Space d => fderiv ℝ (Φ z.1) z.2) (P ×ˢ univ) := by
  have h' := (h.fderiv_of_isOpen (hP.prod isOpen_univ) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ E (Space d)))
  refine h'.congr ?_
  rintro ⟨p,x⟩ hx
  have hd : DifferentiableAt ℝ (Function.uncurry Φ) (p,x) :=
    (h.contDiffAt ((hP.prod isOpen_univ).mem_nhds hx)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv

theorem smooth_jac_family (hP : IsOpen P)
    (h : ContDiffOn ℝ ∞ (Function.uncurry Φ) (P ×ˢ univ))
    (hne : ∀ p ∈ P, ∀ x, (fderiv ℝ (Φ p) x).det ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry fun p => jac (Φ p)) (P ×ˢ univ) := by
  have h' := smooth_det (smooth_spatial_differential hP h)
  have hs := (h'.pow 2).sqrt (fun z hz => pow_ne_zero _ (hne z.1 hz.1 z.2))
  simp only [Real.sqrt_sq_eq_abs] at hs
  exact hs

theorem smooth_dx_family (hP : IsOpen P)
    (h : ContDiffOn ℝ ∞ (Function.uncurry Φ) (P ×ˢ univ)) (i j : Fin d) :
    ContDiffOn ℝ ∞ (Function.uncurry fun p => dx (Φ p) i j) (P ×ˢ univ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp
    ((smooth_spatial_differential hP h).clm_apply contDiffOn_const) (mapsTo_univ _ _)

/-- A fixed displacement of a chart gives an ambient change of variables. -/
def chartChange (C : GraphChart Ω x₀) {p : Space d} (hp : p ∈ C.P) : Change Ω where
  φ := C.Φ p
  ψ := C.Ψ p
  smooth := smooth_slice C.smooth hp
  smoothInv := smooth_slice C.smoothInv hp
  left := C.left p hp
  right := C.right p hp
  maps := C.maps p hp
  mapsInv := C.mapsInv p hp

end Kirchhoff.Weights.Domains.BoundaryJet
