module

public import Weights.BoundaryRegularChange
public import Weights.BoundaryRegularPull
public import Weights.BoundaryRegularProduct

/-!
# L² transport and adjoint transport of compactly supported tests
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet.Change

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (c : Change Ω)

def homeo : Space d ≃ₜ Space d where
  toFun := c.φ
  invFun := c.ψ
  left_inv := c.left
  right_inv := c.right
  continuous_toFun := c.smooth.continuous
  continuous_invFun := c.smoothInv.continuous

theorem map_measure (ho : IsOpen Ω) :
    (μ Ω).map c.φ = (μ Ω).withDensity (fun x => ENNReal.ofReal (jac c.ψ x)) := by
  have hd (x : Space d) (_ : x ∈ Ω) :
      HasFDerivWithinAt c.ψ (fderiv ℝ c.ψ x) Ω x :=
    (c.smoothInv.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h := map_withDensity_abs_det_fderiv_eq_addHaar volume
    ho.measurableSet.nullMeasurableSet hd c.right.injective.injOn
  rw [show c.ψ '' Ω = Ω from c.symm.image] at h
  have h' := congrArg (Measure.map c.φ) h
  rw [Measure.map_map c.smooth.continuous.measurable c.smoothInv.continuous.measurable,
    c.right.comp_eq_id, Measure.map_id] at h'
  exact h'.symm

theorem nonsingular (ho : IsOpen Ω) : QuasiMeasurePreserving c.φ (μ Ω) (μ Ω) := by
  refine ⟨c.smooth.continuous.aemeasurable, ?_⟩
  rw [c.map_measure ho]
  exact withDensity_absolutelyContinuous _ _

theorem map_le (ho : IsOpen Ω) {C : ℝ} (hC : ∀ x ∈ Ω, jac c.ψ x ≤ C) :
    (μ Ω).map c.φ ≤ ENNReal.ofReal C • μ Ω := by
  rw [c.map_measure ho, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using ENNReal.ofReal_le_ofReal (hC x hx)

/-- The unweighted pullback. Its operator norm is bounded by the square root
of a bound on the inverse Jacobian. -/
def R : H Ω →L[ℝ] H Ω := pull Ω Ω c.φ

theorem norm_R_le (ho : IsOpen Ω) {C : ℝ} (hC : ∀ x ∈ Ω, jac c.ψ x ≤ C) :
    ‖c.R‖ ≤ pullBound (ENNReal.ofReal C) :=
  norm_pull_le (c.nonsingular ho) ENNReal.ofReal_ne_top (c.map_le ho hC)

theorem jac_smooth : ContDiff ℝ ∞ (jac c.φ) := smooth_jac c.smooth c.det_ne

theorem R_ae (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H Ω) :
    c.R u =ᵐ[μ Ω] u ∘ c.φ := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    c.symm.jac_smooth.continuous.continuousOn
  refine pull_ae (c.nonsingular ho) ENNReal.ofReal_ne_top (c.map_le ho (C := C) ?_) u
  exact fun x hx => (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hC x (subset_closure hx)))

theorem R_rep (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : H Ω} {f : Space d → ℝ} (h : u =ᵐ[μ Ω] f) :
    c.R u =ᵐ[μ Ω] f ∘ c.φ :=
  (c.R_ae ho hb u).trans ((c.nonsingular ho).ae_eq_comp h)

theorem R_left (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H Ω) :
    c.symm.R (c.R u) = u := by
  apply Lp.ext
  refine (c.symm.R_rep ho hb (c.R_ae ho hb u)).trans ?_
  exact Eventually.of_forall (fun x => congrArg (fun y => u y) (c.right x))

theorem R_right (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H Ω) :
    c.R (c.symm.R u) = u := c.symm.R_left ho hb u

theorem change_inner (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u v : H Ω) :
    ⟪mult Ω (jac c.φ) (c.R u), c.R v⟫ = ⟪u,v⟫ := by
  have hd (x : Space d) (_ : x ∈ Ω) :
      HasFDerivWithinAt c.φ (fderiv ℝ c.φ x) Ω x :=
    (c.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    ho.measurableSet hd c.left.injective.injOn (fun x => ⟪u x,v x⟫)
  rw [c.image] at h
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards [mult_ae ho hb c.jac_smooth.continuous (c.R u),
    c.R_ae ho hb u, c.R_ae ho hb v] with x hm hu hv
  rw [hm, hu, hv, Real.inner_apply, Real.inner_apply]
  simp only [Function.comp_apply, smul_eq_mul, jac]
  ring

/-- Compact support stays strictly inside Ω after transport. -/
def pullTest (η : Test Ω) : Test Ω where
  f := η.f ∘ c.φ
  smooth := η.smooth.comp c.smooth
  compact := η.compact.comp_homeomorph c.homeo
  inside := by
    intro x hx
    have hφ : c.φ x ∈ tsupport η.f := tsupport_comp_subset_preimage η.f c.smooth.continuous hx
    exact (c.left x) ▸ c.mapsInv (η.inside hφ)

theorem pullTest_val (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (η : Test Ω) :
    (c.pullTest η).val = c.R η.val :=
  Lp.ext ((c.pullTest η).val_ae.trans (c.R_rep ho hb η.val_ae).symm)

def pushTest (η : Test Ω) : Test Ω := multTest c.symm.jac_smooth (c.symm.pullTest η)

theorem adjoint_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H Ω) (η : Test Ω) :
    ⟪c.R u,η.val⟫ = ⟪u,(c.pushTest η).val⟫ := by
  have h := c.symm.change_inner ho hb (c.R u) η.val
  rw [c.R_left ho hb, mult_symmetric ho hb c.symm.jac_smooth.continuous] at h
  unfold pushTest
  rw [multTest_val ho hb, c.symm.pullTest_val ho hb]
  exact h.symm

end Kirchhoff.Weights.Domains.BoundaryJet.Change
