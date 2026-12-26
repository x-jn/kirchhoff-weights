module

public import Weights.BoundaryRegularPlot
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Smooth multiplier families on bounded open sets

The uniform Taylor estimate is taken on the compact closure of the spatial
set. It applies only to the smooth coefficients of a change of variables.
No boundary values of the functions being multiplied enter the argument.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {U : Set (Space d)} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {a : E → Space d → ℝ}

namespace BoundaryJet

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem slice_memLp_top {B : Type*} [NormedAddCommGroup B]
    (ho : IsOpen U) (hb : Bornology.IsBounded U) {b : E × Space d → B}
    (h : ContinuousOn b (P ×ˢ univ)) {p : E} (hp : p ∈ P) :
    MemLp (fun x => b (p,x)) ⊤ (μ U) := by
  have h' : Continuous (fun x => b (p,x)) :=
    h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hp, mem_univ _⟩)
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn h'.continuousOn
  apply memLp_top_of_bound h'.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using hC x (subset_closure hx)

/-- Uniform first-order remainder, retaining the parameter differential as
a continuous linear map at each spatial point. -/
theorem uniform_remainder (hb : Bornology.IsBounded U) (hP : IsOpen P)
    {b : E × Space d → E →L[ℝ] ℝ} (hc : ContinuousOn b (P ×ˢ univ))
    (hd : ∀ p ∈ P, ∀ x, HasFDerivAt (fun q => a q x) (b (p,x)) p)
    {p : E} (hp : p ∈ P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ U, ‖a q x - a p x - b (p,x) (q-p)‖ ≤ ε * ‖q-p‖ := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hP.mem_nhds hp)
  have hk := (isCompact_closedBall p r).prod hb.isCompact_closure
  have hu := hk.uniformContinuousOn_of_continuous (hc.mono (prod_mono hsub (subset_univ (closure U))))
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  let V := ball p (min r δ)
  have hV : V ⊆ closedBall p r :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hpV : p ∈ V := mem_ball_self (lt_min hr hδ)
  filter_upwards [ball_mem_nhds p (lt_min hr hδ)] with q hq
  intro x hx
  have hD (z : E) (hz : z ∈ V) :
      HasFDerivWithinAt (fun w => a w x) (b (z,x)) V z :=
    (hd z (hsub (hV hz)) x).hasFDerivWithinAt
  refine (convex_ball p (min r δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hD (fun z hz => ?_) hpV hq
  have hzδ : dist z p < δ :=
    lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
  have hx' := subset_closure hx
  have hm : dist (z,x) (p,x) < δ := by simpa [Prod.dist_eq, hδ] using hzδ
  rw [← dist_eq_norm]
  exact (hbound (z,x) ⟨hV hz,hx'⟩ (p,x) ⟨hV hpV,hx'⟩ hm).le

private theorem Linfty_derivative (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hP : IsOpen P) {b : E × Space d → E →L[ℝ] ℝ} (hc : ContinuousOn b (P ×ˢ univ))
    (hd : ∀ p ∈ P, ∀ x, HasFDerivAt (fun q => a q x) (b (p,x)) p)
    {A : E → Lp ℝ ⊤ (μ U)} (hA : ∀ p ∈ P, A p =ᵐ[μ U] a p) {p : E} (hp : p ∈ P) :
    ∃ D : E →L[ℝ] Lp ℝ ⊤ (μ U), HasFDerivAt A D p ∧
      ∀ v, D v =ᵐ[μ U] fun x => b (p,x) v := by
  let B := (slice_memLp_top ho hb hc hp).toLp (fun x => b (p,x))
  let ev : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let D := (ev.compLpL₂ ⊤ (μ U)).flip B
  have hD (v : E) : D v =ᵐ[μ U] fun x => b (p,x) v := by
    refine ((ev v).coeFn_compLp' B).trans ?_
    filter_upwards [(slice_memLp_top ho hb hc hp).coeFn_toLp] with x hx
    exact congrArg (ev v) hx
  refine ⟨D, ?_, hD⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hP.mem_nhds hp, uniform_remainder hb hP hc hd hp hε] with q hq h
  apply Lp.norm_le_of_ae_bound_top (mul_nonneg hε.le (norm_nonneg _))
  filter_upwards [ae_restrict_mem ho.measurableSet, hA q hq, hA p hp,
    hD (q-p), Lp.coeFn_sub (A q - A p) (D (q-p)), Lp.coeFn_sub (A q) (A p)]
    with x hx hq' hp' hd' h1 h2
  simp only [h1, Pi.sub_apply, h2, hq', hp', hd']
  exact h x hx

private theorem smooth_Linfty (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hP : IsOpen P) (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (P ×ˢ univ))
    {A : E → Lp ℝ ⊤ (μ U)} (hA : ∀ p ∈ P, A p =ᵐ[μ U] a p) :
    ContDiffOn ℝ ∞ A P := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing A a <;> (
    let b : E × Space d → E →L[ℝ] ℝ := fun z =>
      (fderiv ℝ (Function.uncurry a) z).comp (ContinuousLinearMap.inl ℝ _ _)
    have hc : ContDiffOn ℝ ∞ b (P ×ˢ univ) :=
      (ha.fderiv_of_isOpen (hP.prod isOpen_univ) (by simp)).clm_comp contDiffOn_const
    have hd (p : E) (hp : p ∈ P) (x : Space d) :
        HasFDerivAt (fun q => a q x) (b (p,x)) p := by
      have h' : DifferentiableAt ℝ (Function.uncurry a) (p,x) :=
        (ha.contDiffAt ((hP.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt
          (by simp)
      exact h'.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)
    have hD := fun p hp => Linfty_derivative ho hb hP hc.continuousOn hd hA (p := p) hp
    have hdA : DifferentiableOn ℝ A P := fun p hp =>
      (hD p hp).choose_spec.1.differentiableAt.differentiableWithinAt
    first
    | exact contDiffOn_zero.mpr hdA.continuousOn
    | rw [Nat.cast_succ]
      apply contDiffOn_succ_of_fderiv_apply hdA (by simp)
      intro v
      rename_i n ih
      apply ih (a := fun p x => b (p,x) v) (hc.clm_apply contDiffOn_const)
      intro p hp
      obtain ⟨D, hD', he⟩ := hD p hp
      rw [hD'.hasFDerivWithinAt.fderivWithin (hP.uniqueDiffOn p hp)]
      exact he v)

end BoundaryJet

/-- Multiplication on restricted real L² is smooth in operator norm. -/
theorem smooth_multiplier (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hP : IsOpen P) (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (P ×ˢ univ)) :
    ∃ M : E → H U →L[ℝ] H U, ContDiffOn ℝ ∞ M P ∧
      ∀ p ∈ P, ∀ v : H U, M p v =ᵐ[μ U] fun x => a p x * v x := by
  classical
  let A : E → Lp ℝ ⊤ (μ U) := fun p => if hp : p ∈ P then
    (BoundaryJet.slice_memLp_top ho hb ha.continuousOn hp).toLp (a p) else 0
  have hA (p : E) (hp : p ∈ P) : A p =ᵐ[μ U] a p := by
    simp only [A, dite_eq_left hp]
    exact MemLp.coeFn_toLp _
  have hs := BoundaryJet.smooth_Linfty ho hb hP ha hA
  let L := (ContinuousLinearMap.mul ℝ ℝ).holderL (μ U) ⊤ 2 2
  refine ⟨L ∘ A, L.contDiff.contDiffOn.comp hs (mapsTo_univ _ _), fun p hp v => ?_⟩
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (A p) v).trans ?_
  filter_upwards [hA p hp] with x hx
  exact congrArg (fun y => y * v x) hx

theorem L2Plot.mul_snd {J : Set ℝ} {f : ℝ × E → Space d → ℝ}
    (hf : L2Plot U (J ×ˢ P) f) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hP : IsOpen P) (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (P ×ˢ univ)) :
    L2Plot U (J ×ˢ P) (fun z x => a z.2 x * f z x) := by
  obtain ⟨M, hM, he⟩ := smooth_multiplier ho hb hP ha
  obtain ⟨F, hF, h⟩ := hf
  have hm : MapsTo Prod.snd (J ×ˢ P) P := fun _ hp => hp.2
  refine ⟨_, (hM.comp contDiffOn_snd hm).clm_apply hF, fun z hz => ?_⟩
  refine EventuallyEq.trans ?_ (he z.2 hz.2 (F z)).symm
  filter_upwards [h z hz] with x hx
  exact congrArg (a z.2 x * ·) hx

end Kirchhoff.Weights.Domains
