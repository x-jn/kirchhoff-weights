module

public import Weights.BoundaryRegularTransport

/-!
# Parameter differentiation on tests

Translations are smooth on a test vector, though in general they are
only strongly continuous on L². The adjoint action on tests is smooth too.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

variable {d : ℕ} {Ω P : Set (Space d)} {x₀ p : Space d}

/-- An ambient smooth function on a bounded spatial set gives a smooth
L² family. Here only the coefficients and the test functions use this. -/
private theorem smooth_class (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hP : IsOpen P) {a : Space d → Space d → ℝ}
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (P ×ˢ univ))
    {F : Space d → H Ω} (he : ∀ q ∈ P, F q =ᵐ[μ Ω] a q) :
    ContDiffOn ℝ ∞ F P := by
  have : IsFiniteMeasure (μ Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hm : MemLp (fun _ : Space d => (1 : ℝ)) 2 (μ Ω) := memLp_const _
  let v := hm.toLp _
  obtain ⟨M,hM,h⟩ := smooth_multiplier ho hb hP ha
  refine (hM.clm_apply (contDiffOn_const (c := v))).congr ?_
  intro q hq
  apply Lp.ext
  refine (he q hq).trans <| EventuallyEq.trans ?_ (h q hq v).symm
  filter_upwards [hm.coeFn_toLp] with x hx
  change a q x = a q x * v x
  rw [show v x = 1 from hx, mul_one]

variable (C : GraphChart Ω x₀)

/-- Translation on scalar L². -/
def tr (p : Space d) : H Ω →L[ℝ] H Ω := pull Ω Ω (C.Φ p)

/-- Adjoint applied to a test, written by change of variables. -/
def testDual (η : Test Ω) (p : Space d) : H Ω :=
  mult Ω (jac (C.Ψ p)) (pull Ω Ω (C.Ψ p) η.val)

theorem tr_pairing (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : p ∈ C.P) (u : H Ω) (η : Test Ω) :
    ⟪tr C p u,η.val⟫ = ⟪u,testDual C η p⟫ := by
  have h := (chartChange C hp).adjoint_test ho hb u η
  rw [Change.pushTest, multTest_val ho hb, Change.pullTest_val _ ho hb] at h
  exact h

theorem tr_test_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (η : Test Ω) :
    ContDiffOn ℝ ∞ (fun q => tr C q η.val) C.P := by
  apply smooth_class ho hb C.openP (a := fun q x => η.f (C.Φ q x))
  · exact η.smooth.contDiffOn.comp C.smooth (mapsTo_univ _ _)
  · exact fun _ hq => (chartChange C hq).R_rep ho hb η.val_ae

theorem testDual_smooth (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (η : Test Ω) :
    ContDiffOn ℝ ∞ (testDual C η) C.P := by
  have hJ := smooth_jac_family C.openP C.smoothInv
    (fun _ hp => (chartChange C hp).symm.det_ne)
  apply (mult_smooth ho hb C.openP hJ).clm_apply
  apply smooth_class ho hb C.openP (a := fun q x => η.f (C.Ψ q x))
  · exact η.smooth.contDiffOn.comp C.smoothInv (mapsTo_univ _ _)
  · exact fun _ hq => (chartChange C hq).symm.R_rep ho hb η.val_ae

/-- Component of a parameter velocity, including the cutoff region. -/
def velocity (v : Space d) (i : Fin d) (p x : Space d) : ℝ :=
  (fderiv ℝ (Function.uncurry C.Φ) (p,x) (v,0)) i

theorem velocity_smooth (v : Space d) (i : Fin d) :
    ContDiffOn ℝ ∞ (Function.uncurry (velocity C v i)) (C.P ×ˢ univ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp
    ((C.smooth.fderiv_of_isOpen (C.openP.prod isOpen_univ) (by simp)).clm_apply
      (contDiffOn_const (c := (v,(0 : Space d))))) (mapsTo_univ _ _)

theorem velocity_slice (v : Space d) (i : Fin d) (hp : p ∈ C.P) :
    ContDiff ℝ ∞ (velocity C v i p) := by
  rw [← contDiffOn_univ]
  exact (velocity_smooth C v i).comp (contDiff_prodMk_right p).contDiffOn
    (fun _ _ => ⟨hp,mem_univ _⟩)

/-- Derivative of the value pullback on a test. -/
def sweep (p v : Space d) (g : Grad Ω) : H Ω :=
  ∑ i, mult Ω (velocity C v i p) (tr C p (g i))

theorem tr_test_derivative (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : p ∈ C.P) (v : Space d) (η : Test Ω) :
    fderiv ℝ (fun q => tr C q η.val) p v = sweep C p v η.grad := by
  let a : ℝ → Space d := fun r => p + r • v
  have h0 : p = a 0 := by simp [a]
  have ha : HasDerivAt a v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hT : a ⁻¹' C.P ∈ 𝓝 (0 : ℝ) :=
    ha.continuousAt.preimage_mem_nhds (C.openP.mem_nhds (by rwa [← h0]))
  have he (r : ℝ) (hr : r ∈ a ⁻¹' C.P) :
      (fun x => η.f (C.Φ (a r) x)) =ᵐ[μ Ω] tr C (a r) η.val :=
    ((chartChange C (show a r ∈ C.P from hr)).R_rep ho hb η.val_ae).symm
  have hf := ((tr_test_smooth C ho hb η).contDiffAt
    (C.openP.mem_nhds hp)).differentiableAt (by simp)
  have hD := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha h0
  apply Lp.ext
  symm
  refine ae_eq_of_hasDerivWithinAt_L2 (mem_of_mem_nhds hT)
    (uniqueDiffWithinAt_of_mem_nhds hT) he hD.hasDerivWithinAt ?_
  let W (i : Fin d) := mult Ω (velocity C v i p) (tr C p (η.grad i))
  have hw (i : Fin d) : W i =ᵐ[μ Ω] fun x =>
      velocity C v i p x * partialD i η.f (C.Φ p x) := by
    have hc := (velocity_slice C v i hp).continuous
    refine (mult_ae ho hb hc _).trans ?_
    filter_upwards [(chartChange C hp).R_rep ho hb (η.grad_ae i)] with x hx
    exact congrArg (velocity C v i p x * ·) hx
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ W, ae_all_iff.mpr hw] with x hx hy
  have hm : DifferentiableAt ℝ (Function.uncurry C.Φ) (p,x) :=
    (C.smooth.contDiffAt ((C.openP.prod isOpen_univ).mem_nhds
      ⟨hp, mem_univ _⟩)).differentiableAt (by simp)
  have hp' : HasDerivAt (fun r => (a r,x)) (v,0) 0 :=
    ha.prodMk (hasDerivAt_const (0 : ℝ) x)
  have hφ := hm.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp' (by rw [← h0])
  have hη := (η.smooth.differentiable (by simp) (C.Φ p x)).hasFDerivAt
  have hg := hη.comp_hasDerivAt_of_eq 0 hφ (by simp [Function.uncurry, h0.symm])
  have hsum : sweep C p v η.grad x =
      fderiv ℝ η.f (C.Φ p x) (fderiv ℝ (Function.uncurry C.Φ) (p,x) (v,0)) := by
    rw [expand_linear]
    exact hx.trans (Finset.sum_congr rfl (fun i _ => hy i))
  rw [hsum]
  exact hg.hasDerivWithinAt

end Kirchhoff.Weights.Domains.BoundaryJet
