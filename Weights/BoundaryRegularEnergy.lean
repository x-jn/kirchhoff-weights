module

public import Weights.BoundaryRegularTransport
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Coefficients of the translated energy form

The shifted form includes the L² term. Its Riesz operator on the fixed
form domain equals the identity at zero displacement, also in the
Neumann case. This avoids making a Poincaré assumption.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d} {b : Boundary}

section Abstract

variable {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- The real adjoint is linear in its operator argument. -/
def adjR : (A →L[ℝ] B) →L[ℝ] B →L[ℝ] A where
  toFun := adjoint
  map_add' := map_add _
  map_smul' := by intro r T; simp
  cont := adjoint.continuous

theorem adjR_pair (e : A →L[ℝ] B) (u : B) (v : A) :
    ⟪adjR e u,v⟫ = ⟪u,e v⟫ :=
  adjoint_inner_left e v u

private theorem adjR_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {e : E → A →L[ℝ] B} (h : ContDiffOn ℝ ∞ e P) :
    ContDiffOn ℝ ∞ (fun p => adjR (e p)) P :=
  (adjR (A := A) (B := B)).contDiff.contDiffOn.comp h (mapsTo_univ _ _)

private theorem graph_lift_iff (e : A →L[ℝ] B) (hd : DenseRange e) (x f : B) :
    (x,f) ∈ (ClosedForm.operator e).graph ↔ e (adjR e (f+x)) = x :=
  ClosedForm.mem_graph_iff hd x f

private theorem graph_deriv_aux (e : A →L[ℝ] B) (hd : DenseRange e)
    {J : Set ℝ} (hu : UniqueDiffOn ℝ J) {u f : ℝ → B}
    (h : ∀ t ∈ J, (u t,f t) ∈ (ClosedForm.operator e).graph)
    (hs : ContDiffOn ℝ ∞ u J) (hr : ContDiffOn ℝ ∞ f J) {t : ℝ} (ht : t ∈ J) :
    (derivWithin u J t,derivWithin f J t) ∈ (ClosedForm.operator e).graph := by
  rw [ClosedForm.mem_graph_iff hd]
  have h1 := (hs.differentiableOn (by simp) t ht).hasDerivWithinAt
  have h2 := (hr.differentiableOn (by simp) t ht).hasDerivWithinAt
  let L := ClosedForm.inverse e
  have hL := L.hasFDerivAt.comp_hasDerivWithinAt t (h2.add h1)
  have he : EqOn u (fun s => L (f s + u s)) J :=
    fun s h' => ((ClosedForm.mem_graph_iff hd _ _).mp (h s h')).symm
  exact ((hL.congr he (he ht)).derivWithin (hu t ht)).symm

end Abstract

/-- State in the form space represented by the resolvent. -/
def lift (b : Boundary) (u f : H Ω) : EnergySpace Ω b :=
  adjR (A := EnergySpace Ω b) (B := H Ω) (embedding Ω b) (f + u)

theorem embedding_lift (ho : IsOpen Ω) {u f : H Ω}
    (h : (u,f) ∈ (laplacian Ω b).graph) : embedding Ω b (lift b u f) = u := by
  unfold laplacian at h
  unfold lift
  exact (@graph_lift_iff (EnergySpace Ω b) (H Ω) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (embedding Ω b) (embedding_dense ho b) u f).mp h

theorem inner_lift (u f : H Ω) (v : EnergySpace Ω b) :
    ⟪lift b u f,v⟫ = ⟪f + u,embedding Ω b v⟫ := by
  unfold lift
  exact @adjR_pair (EnergySpace Ω b) (H Ω) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (embedding Ω b) (f+u) v

/-- Graph relations persist after one-sided time differentiation by
differentiating the bounded resolvent identity. -/
theorem graph_deriv (ho : IsOpen Ω) {J : Set ℝ} (hu : UniqueDiffOn ℝ J)
    {u f : ℝ → H Ω} (h : ∀ t ∈ J, (u t,f t) ∈ (laplacian Ω b).graph)
    (hs : ContDiffOn ℝ ∞ u J) (hr : ContDiffOn ℝ ∞ f J) {t : ℝ} (ht : t ∈ J) :
    (derivWithin u J t,derivWithin f J t) ∈ (laplacian Ω b).graph := by
  unfold laplacian at h ⊢
  exact @graph_deriv_aux (EnergySpace Ω b) (H Ω) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (embedding Ω b) (embedding_dense ho b)
    J hu u f h hs hr t ht

/-- The original i-th gradient component, evaluated in the new variables
by applying the inverse Jacobian to the new gradient. -/
def movedGrad (Ω : Set (Space d)) (b : Boundary) (φ ψ : Space d → Space d)
    (i : Fin d) : EnergySpace Ω b →L[ℝ] H Ω :=
  ∑ j, (mult Ω (dx ψ i j ∘ φ)).comp
    ((PiLp.proj 2 (fun _ : Fin d => H Ω) j).comp (gradient Ω b))

theorem movedGrad_apply (φ ψ : Space d → Space d) (i : Fin d) (u : EnergySpace Ω b) :
    movedGrad Ω b φ ψ i u = ∑ j, mult Ω (dx ψ i j ∘ φ) (gradient Ω b u j) := by
  unfold movedGrad
  rw [sum_apply]
  rfl

/-- The Riesz operator on the fixed Hilbert form domain. -/
def formOp (Ω : Set (Space d)) (b : Boundary) (φ ψ : Space d → Space d) :
    EnergySpace Ω b →L[ℝ] EnergySpace Ω b :=
  let W := mult Ω (jac φ)
  let e := embedding Ω b
  let D := movedGrad Ω b φ ψ
  (adjR (A := EnergySpace Ω b) (B := H Ω) e).comp (W.comp e) + ∑ i, (adjR (A := EnergySpace Ω b) (B := H Ω) (D i)).comp (W.comp (D i))

theorem formOp_inner (φ ψ : Space d → Space d) (u v : EnergySpace Ω b) :
    ⟪formOp Ω b φ ψ u,v⟫ =
    ⟪mult Ω (jac φ) (embedding Ω b u),embedding Ω b v⟫ +
      ∑ i, ⟪mult Ω (jac φ) (movedGrad Ω b φ ψ i u),movedGrad Ω b φ ψ i v⟫ := by
  simp only [formOp, add_apply, sum_apply, comp_apply, inner_add_left, sum_inner,
    adjR_pair]

variable (C : GraphChart Ω x₀)

theorem jac_chart_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry fun p => jac (C.Φ p)) (C.P ×ˢ univ) :=
  smooth_jac_family C.openP C.smooth (fun _ hp => (chartChange C hp).det_ne)

theorem invJac_chart_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry fun p => jac (C.Ψ p)) (C.P ×ˢ univ) :=
  smooth_jac_family C.openP C.smoothInv (fun _ hp => (chartChange C hp).symm.det_ne)

theorem movedGrad_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (b : Boundary) (i : Fin d) :
    ContDiffOn ℝ ∞ (fun p => movedGrad Ω b (C.Φ p) (C.Ψ p) i) C.P := by
  have h (j : Fin d) : ContDiffOn ℝ ∞
      (Function.uncurry fun p => dx (C.Ψ p) i j ∘ C.Φ p) (C.P ×ˢ univ) :=
    (smooth_dx_family C.openP C.smoothInv i j).comp
      (contDiffOn_fst.prodMk C.smooth) (fun _ hp => ⟨hp.1, mem_univ _⟩)
  exact ContDiffOn.sum fun j _ => (mult_smooth ho hb C.openP (h j)).clm_comp contDiffOn_const

theorem formOp_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (b : Boundary) :
    ContDiffOn ℝ ∞ (fun p => formOp Ω b (C.Φ p) (C.Ψ p)) C.P := by
  have hw := mult_smooth ho hb C.openP (jac_chart_smooth C)
  have hD := movedGrad_smooth C ho hb b
  have hA (i : Fin d) : ContDiffOn ℝ ∞
      (fun p => adjR (A := EnergySpace Ω b) (B := H Ω) (movedGrad Ω b (C.Φ p) (C.Ψ p) i)) C.P :=
    adjR_smooth (A := EnergySpace Ω b) (B := H Ω) (hD i)
  exact (contDiffOn_const.clm_comp (hw.clm_comp contDiffOn_const)).add
    (ContDiffOn.sum fun i _ => (hA i).clm_comp (hw.clm_comp (hD i)))

end Kirchhoff.Weights.Domains.BoundaryJet
