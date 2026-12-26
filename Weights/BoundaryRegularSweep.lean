module

public import Weights.BoundaryRegularTests
public import Weights.BoundaryRegularDual

/-!
# Differentiation under a moving chart

We first differentiate the adjoint transport against a smooth test.
A second use of the scalar tests identifies its derivative as a sum of
divergences. The resulting formula holds for every weak gradient.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

variable {d : ℕ} {Ω : Set (Space d)} {x₀ p : Space d} {J : Set ℝ}
  (C : GraphChart Ω x₀)

/-- The derivative of the adjoint transport is computed first on
test functions, where differentiation of the pullback is elementary. -/
theorem testDual_deriv_pairing (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : p ∈ C.P) (η θ : Test Ω) (v : Space d) :
    ⟪θ.val,fderiv ℝ (testDual C η) p v⟫ = ⟪sweep C p v θ.grad,η.val⟫ := by
  let T (q : Space d) := tr C q θ.val
  have ht : DifferentiableAt ℝ T p :=
    ((tr_test_smooth C ho hb θ).contDiffAt (C.openP.mem_nhds hp)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (testDual C η) p :=
    ((testDual_smooth C ho hb η).contDiffAt (C.openP.mem_nhds hp)).differentiableAt (by simp)
  have h : (probe θ) ∘ testDual C η =ᶠ[𝓝 p] (probe η) ∘ T := by
    filter_upwards [C.openP.mem_nhds hp] with q hq
    rw [Function.comp_apply, Function.comp_apply, probe_apply, probe_apply, real_inner_comm]
    exact (tr_pairing C ho hb hq θ.val η).symm
  have he := congrArg (fun L : Space d →L[ℝ] ℝ => L v) (h.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp p (probe θ).differentiableAt hd,
    fderiv_comp p (probe η).differentiableAt ht,
    (probe θ).fderiv, (probe η).fderiv] at he
  change probe θ (fderiv ℝ (testDual C η) p v) =
    probe η (fderiv ℝ (fun q => tr C q θ.val) p v) at he
  rw [probe_apply, probe_apply, tr_test_derivative C ho hb hp, real_inner_comm] at he
  exact he

private def velocityTest (hp : p ∈ C.P) (v : Space d) (η : Test Ω) (i : Fin d) : Test Ω :=
  (chartChange C hp).pushTest (multTest (velocity_slice C v i hp) η)

private theorem sweep_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : p ∈ C.P) (v : Space d) (g : Grad Ω) (η : Test Ω) :
    ⟪sweep C p v g,η.val⟫ = ∑ i, ⟪g i,(velocityTest C hp v η i).val⟫ := by
  rw [sweep, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [velocityTest, ← (chartChange C hp).adjoint_test ho hb, multTest_val ho hb,
    mult_symmetric ho hb (velocity_slice C v i hp).continuous]
  rfl

private theorem testDual_divergence (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : p ∈ C.P) (v : Space d) (η : Test Ω) :
    fderiv ℝ (testDual C η) p v = -∑ i, ((velocityTest C hp v η i).der i).val := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_test ho
  intro θ
  rw [inner_sub_left, sub_eq_zero, real_inner_comm, real_inner_comm θ.val (-_),
    testDual_deriv_pairing C ho hb hp, sweep_test C ho hb hp, inner_neg_right, inner_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => θ.by_parts (velocityTest C hp v η i) i

theorem weak_sweep (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : p ∈ C.P) (v : Space d) {u : H Ω} {g : Grad Ω} (h : IsWeakGradient u g)
    (η : Test Ω) : ⟪sweep C p v g,η.val⟫ = ⟪u,fderiv ℝ (testDual C η) p v⟫ := by
  rw [testDual_divergence C ho hb hp, sweep_test C ho hb hp,
    inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h (velocityTest C hp v η i) i

/-- Strong continuity from the adjoint on tests and the exact norm formula. -/
theorem tr_continuous (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℝ → H Ω} (hu : ContinuousOn u J) :
    ContinuousOn (fun z => tr C z.2 (u z.1)) (J ×ˢ C.P) := by
  have h₁ : MapsTo Prod.fst (J ×ˢ C.P) J := fun _ hz => hz.1
  have h₂ : MapsTo Prod.snd (J ×ˢ C.P) C.P := fun _ hz => hz.2
  have hu' := hu.comp continuousOn_fst h₁
  have hJ := smooth_jac_family C.openP C.smoothInv
    (fun _ hp => (chartChange C hp).symm.det_ne)
  have hw := (mult_smooth ho hb C.openP hJ).continuousOn.comp continuousOn_snd h₂
  refine continuousOn_of_sq_and_probes ho ?_ ?_
  · refine ((hw.clm_apply hu').inner hu').congr ?_
    intro z hz
    let c := chartChange C hz.2
    have h := c.symm.change_inner ho hb (c.R (u z.1)) (c.R (u z.1))
    rw [c.R_left ho hb, real_inner_self_eq_norm_sq] at h
    exact h.symm
  · intro η
    have hd := (testDual_smooth C ho hb η).continuousOn.comp continuousOn_snd h₂
    exact (hu'.inner hd).congr (fun z hz => tr_pairing C ho hb hz.2 (u z.1) η)

variable {u : ℝ → H Ω} {g : ℝ → Grad Ω}

/-- Weak differential in the time and translation variables. -/
theorem tr_probes (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {Q : Set (Space d)} (hQ : Q ⊆ C.P)
    (hu : ContDiffOn ℝ ∞ u J) (hg : ∀ t ∈ J, IsWeakGradient (u t) (g t))
    {z : ℝ × Space d} (hz : z ∈ J ×ˢ Q) (η : Test Ω) :
    ∃ L : ℝ × Space d →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y => ⟪tr C y.2 (u y.1),η.val⟫) L (J ×ˢ Q) z ∧
      ∀ v : ℝ × Space d,
        ⟪sweep C z.2 v.2 (g z.1) + v.1 • tr C z.2 (derivWithin u J z.1),η.val⟫ = L v := by
  have h₁ : MapsTo Prod.fst (J ×ˢ Q) J := fun _ hy => hy.1
  have ht := (hu.differentiableOn (by simp) z.1 hz.1).hasDerivWithinAt
  have ha := ht.hasFDerivWithinAt.comp z hasFDerivAt_fst.hasFDerivWithinAt h₁
  have hD := ((testDual_smooth C ho hb η).contDiffAt
    (C.openP.mem_nhds (hQ hz.2))).differentiableAt (by simp)
  have hd := hD.hasFDerivAt.comp z hasFDerivAt_snd
  have he : EqOn (fun y => ⟪tr C y.2 (u y.1),η.val⟫)
      (fun y => ⟪u y.1,testDual C η y.2⟫) (J ×ˢ Q) :=
    fun y hy => tr_pairing C ho hb (hQ hy.2) (u y.1) η
  refine ⟨_, (ha.inner ℝ hd.hasFDerivWithinAt).congr' he hz, fun v => ?_⟩
  rw [inner_add_left, weak_sweep C ho hb (hQ hz.2) _ (hg _ hz.1), real_inner_smul_left,
    tr_pairing C ho hb (hQ hz.2), ContinuousLinearMap.comp_apply, fderivInnerCLM_apply]
  change _ = ⟪u z.1,fderiv ℝ (testDual C η) z.2 v.2⟫ +
    ⟪v.1 • derivWithin u J z.1,testDual C η z.2⟫
  rw [real_inner_smul_left]

/-- One more joint derivative follows from control of the translated
time derivative and all translated gradient components. -/
theorem tr_succ (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hJ : Convex ℝ J) (hJ' : UniqueDiffOn ℝ J)
    {Q : Set (Space d)} (hQ : Q ⊆ C.P) (hoQ : IsOpen Q) (hcQ : Convex ℝ Q)
    (hu : ContDiffOn ℝ ∞ u J) (hg : ∀ t ∈ J, IsWeakGradient (u t) (g t)) {n : ℕ}
    (ht : ContDiffOn ℝ n (fun z => tr C z.2 (derivWithin u J z.1)) (J ×ˢ Q))
    (hx : ∀ i, ContDiffOn ℝ n (fun z => tr C z.2 (g z.1 i)) (J ×ˢ Q)) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (fun z => tr C z.2 (u z.1)) (J ×ˢ Q) := by
  have h₂ : MapsTo Prod.snd (J ×ˢ Q) C.P := fun _ hz => hQ hz.2
  refine smooth_succ_of_probes ho (hJ.prod hcQ) (hJ'.prod hoQ.uniqueDiffOn)
    (G := fun z v => sweep C z.2 v.2 (g z.1) + v.1 • tr C z.2 (derivWithin u J z.1))
    ?_ (fun _ hz η => tr_probes C ho hb hQ hu hg hz η)
  intro v
  refine ContDiffOn.add ?_ ((contDiffOn_const (c := v.1)).smul ht)
  unfold sweep
  apply ContDiffOn.sum
  intro i _
  have hw := mult_smooth ho hb C.openP (velocity_smooth C v.2 i)
  exact ((hw.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp contDiffOn_snd h₂).clm_apply (hx i)

end Kirchhoff.Weights.Domains.BoundaryJet
