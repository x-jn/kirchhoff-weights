module

public import Weights.BoundaryRegularEnergy
public import Weights.BoundaryRegularWeak

/-!
# Translated variational equation

On one parameter ball, independent of the datum and of the power of
the Laplacian, the translated original gradient is a smooth family of
bounded operators applied to the translated shifted right-hand side.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d} {b : Boundary}

namespace Change

variable (c : Change Ω)

theorem movedGrad_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) (i : Fin d) :
    movedGrad Ω b c.φ c.ψ i u = c.R (gradient Ω b (c.symm.action ho hb u) i) := by
  rw [movedGrad_apply, c.R_gradient_inv ho hb]

theorem movedGrad_action (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : EnergySpace Ω b) (i : Fin d) :
    movedGrad Ω b c.φ c.ψ i (c.action ho hb u) = c.R (gradient Ω b u i) := by
  rw [c.movedGrad_eq ho hb, c.action_left ho hb]

theorem formOp_action (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u v : EnergySpace Ω b) :
    ⟪formOp Ω b c.φ c.ψ (c.action ho hb u),v⟫ = ⟪u,c.symm.action ho hb v⟫ := by
  have he : embedding Ω b v = c.R (embedding Ω b (c.symm.action ho hb v)) := by
    rw [c.symm.embedding_action ho hb, c.R_right ho hb]
  rw [formOp_inner, c.embedding_action ho hb, he, c.change_inner ho hb, energy_inner,
    PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c.movedGrad_action ho hb, c.movedGrad_eq ho hb v, c.change_inner ho hb]

theorem formOp_lift (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (b : Boundary)
    (u f : H Ω) :
    formOp Ω b c.φ c.ψ (c.action ho hb (lift b u f)) =
      adjR (A := EnergySpace Ω b) (B := H Ω) (embedding Ω b)
        (mult Ω (jac c.φ) (c.R (f+u))) := by
  apply ext_inner_right ℝ
  intro v
  rw [c.formOp_action ho hb, inner_lift, c.symm.embedding_action ho hb, adjR_pair]
  have h := c.change_inner ho hb (f+u) (c.symm.R (embedding Ω b v))
  rw [c.R_right ho hb] at h
  exact h.symm

theorem formOp_of_id (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (b : Boundary) (h : c.φ = _root_.id) :
    formOp Ω b c.φ c.ψ = ContinuousLinearMap.id ℝ _ := by
  have he (u : EnergySpace Ω b) : c.action ho hb u = u := by
    apply embedding_injective ho b
    rw [c.embedding_action ho hb]
    apply MeasureTheory.Lp.ext
    refine (c.R_ae ho hb _).trans ?_
    rw [h, Function.comp_id]
  have hi (u : EnergySpace Ω b) : c.symm.action ho hb u = u := by
    have h' := c.action_left ho hb u
    rwa [he] at h'
  ext1 u
  apply ext_inner_right ℝ
  intro v
  have hv := c.formOp_action ho hb u v
  rw [he, hi] at hv
  exact hv

end Change

variable (C : GraphChart Ω x₀)

/-- The operator sending the translated shifted residual to one translated
component of the original gradient. -/
def solver (b : Boundary) (i : Fin d) (p : Space d) : H Ω →L[ℝ] H Ω :=
  let A := formOp Ω b (C.Φ p) (C.Ψ p)
  let e := adjR (A := EnergySpace Ω b) (B := H Ω) (embedding Ω b)
  (movedGrad Ω b (C.Φ p) (C.Ψ p) i).comp
    (A.inverse.comp (e.comp (mult Ω (jac (C.Φ p)))))

theorem solver_apply (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : Space d} (hp : p ∈ C.P) (hi : (formOp Ω b (C.Φ p) (C.Ψ p)).IsInvertible)
    (i : Fin d) (u f : H Ω) :
    solver C b i p (pull Ω Ω (C.Φ p) (f + u)) =
      pull Ω Ω (C.Φ p) (gradient Ω b (lift b u f) i) := by
  let c := chartChange C hp
  let A := formOp Ω b c.φ c.ψ
  have hA : A.IsInvertible := hi
  have h := hA.inverse_apply_self (c.action ho hb (lift b u f))
  change A.inverse (formOp Ω b c.φ c.ψ (c.action ho hb (lift b u f))) = _ at h
  rw [c.formOp_lift ho hb] at h
  exact (congrArg (movedGrad Ω b c.φ c.ψ i) h).trans (c.movedGrad_action ho hb _ i)

theorem solver_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {Q : Set (Space d)} (hQ : Q ⊆ C.P)
    (hi : ∀ p ∈ Q, (formOp Ω b (C.Φ p) (C.Ψ p)).IsInvertible) (i : Fin d) :
    ContDiffOn ℝ ∞ (solver C b i) Q := by
  have hA : ContDiffOn ℝ ∞
      (fun p => (formOp Ω b (C.Φ p) (C.Ψ p)).inverse) Q := by
    intro p hp
    exact (hi p hp).contDiffAt_map_inverse.comp_contDiffWithinAt p
      ((formOp_smooth C ho hb b).mono hQ p hp)
  have hW := (mult_smooth ho hb C.openP (jac_chart_smooth C)).mono hQ
  exact ((movedGrad_smooth C ho hb b i).mono hQ).clm_comp
    (hA.clm_comp (contDiffOn_const.clm_comp hW))

theorem solver_ball (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (b : Boundary) :
    ∃ Q : Set (Space d), Q ⊆ C.P ∧ 0 ∈ Q ∧ IsOpen Q ∧ Convex ℝ Q ∧
      ∀ p ∈ Q, (formOp Ω b (C.Φ p) (C.Ψ p)).IsInvertible := by
  have hA := (formOp_smooth C ho hb b).continuousOn.continuousAt (C.openP.mem_nhds C.zero)
  have h0 : (formOp Ω b (C.Φ 0) (C.Ψ 0)).IsInvertible := by
    have h := (chartChange C C.zero).formOp_of_id ho hb b C.origin
    change formOp Ω b (C.Φ 0) (C.Ψ 0) = _ at h
    rw [h]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have h := (hA.eventually h0.eventually_nhds).and (C.openP.eventually_mem C.zero)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨ball 0 r, fun _ hp => (hr' hp).2, mem_ball_self hr, isOpen_ball,
    convex_ball _ _, fun _ hp => (hr' hp).1⟩

end Kirchhoff.Weights.Domains.BoundaryJet
