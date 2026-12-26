module

public import Weights.EikonalHamilton
public import Weights.EikonalTransport

@[expose] public section

/-!
# A local smooth phase for a positive cometric

The time of a characteristic launched from a hyperplane serves as a smooth
coordinate. Transport of the canonical one-form identifies its gradient
with the endpoint momentum divided by the Hamiltonian.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights
namespace Eikonal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {G : E → E →L[ℝ] E} {a : E × E}

/-- Read off the gradient of the launch time in the endpoint chart. -/
theorem phase_of_chart {Y : E → E × E} {τ : E →L[ℝ] ℝ} (hy : ContDiff ℝ ∞ Y)
    (hx : HasFDerivAt (fun v => (Y v).1) (ContinuousLinearMap.id ℝ E) 0)
    (hgood : ∀ᶠ v in 𝓝 (0 : E), 0 < ⟪G (Y v).1 (Y v).2, (Y v).2⟫ ∧
      ∀ u, ⟪(Y v).2, fderiv ℝ (fun w => (Y w).1) v u⟫ = τ u * speed G (Y v)) :
    ∃ ψ : E → ℝ, ∀ᶠ x in 𝓝 (Y 0).1,
      ContDiffAt ℝ ∞ ψ x ∧ ⟪G x (gradient ψ x), gradient ψ x⟫ = 1 := by
  let X : E → E := fun v => (Y v).1
  have hs : ContDiff ℝ ∞ X := hy.fst
  obtain ⟨J, h0, hj⟩ := exists_smooth_inverse hs hx
  have hj0 : Tendsto J (𝓝 (X 0)) (𝓝 0) := by
    have h := hj.self_of_nhds.1.continuousAt.tendsto
    rw [h0] at h
    exact h
  refine ⟨τ ∘ J, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hj, hj0.eventually hgood] with x hnear hprop
  obtain ⟨hJ, he⟩ := hnear.self_of_nhds
  obtain ⟨hp, hpair⟩ := hprop
  refine ⟨τ.contDiff.contDiffAt.comp x hJ, ?_⟩
  have hd := (hJ.differentiableAt (by simp)).hasFDerivAt
  have hcomp := ((hs.differentiable (by simp) _).hasFDerivAt.comp x hd)
  have hid : id =ᶠ[𝓝 x] X ∘ J := hnear.mono fun _ hu => hu.2.symm
  have hu (w : E) : fderiv ℝ X (J x) (fderiv ℝ J x w) = w :=
    DFunLike.congr_fun ((hcomp.congr_of_eventuallyEq hid).unique (hasFDerivAt_id x)) w
  have hgrad : gradient (τ ∘ J) x = (speed G (Y (J x)))⁻¹ • (Y (J x)).2 := by
    apply ext_inner_right ℝ
    intro w
    have hq : ⟪(Y (J x)).2, fderiv ℝ X (J x) (fderiv ℝ J x w)⟫ =
        τ (fderiv ℝ J x w) * speed G (Y (J x)) := hpair _
    rw [hu] at hq
    have hpos : 0 < speed G (Y (J x)) := Real.sqrt_pos.mpr hp
    rw [inner_gradient_left, (τ.hasFDerivAt.comp x hd).fderiv,
      ContinuousLinearMap.comp_apply, real_inner_smul_left, hq]
    field_simp
  rw [hgrad]
  have hnorm := normalize_speed (G := G) (z := Y (J x)) hp
  change (Y (J x)).1 = x at he
  rw [he] at hnorm
  exact hnorm

/-- Local existence requires just one positive cotangent direction at the
chosen point. The other directions can have arbitrary signature. -/
theorem exists_phase_near (hg : ∀ᶠ x in 𝓝 a.1, ContDiffAt ℝ ∞ G x)
    (hp : 0 < ⟪G a.1 a.2, a.2⟫) :
    ∃ ψ : E → ℝ, ∀ᶠ x in 𝓝 a.1, ContDiffAt ℝ ∞ ψ x ∧
      ⟪G x (gradient ψ x), gradient ψ x⟫ = 1 := by
  have hc : ContinuousAt (fun z : E × E => ⟪G z.1 z.2, z.2⟫) a :=
    ((hg.self_of_nhds.continuousAt.comp continuousAt_fst).clm_apply
      continuousAt_snd).inner continuousAt_snd
  have hpos : ∀ᶠ z in 𝓝 a, 0 < ⟪G z.1 z.2, z.2⟫ := hc.eventually (lt_mem_nhds hp)
  have hs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ (speed G) z := by
    have hbase : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ G z.1 :=
      continuous_fst.continuousAt.eventually hg
    filter_upwards [hbase, hpos] with z hz hz'
    exact smooth_speed hz hz'
  obtain ⟨F, Φ, hfeq, hF, hφ, hzero, hd⟩ := exists_smooth_flow
    (F := field (speed G)) (a := a) (hs.mono fun _ h => smooth_field h)
  have he : ∀ᶠ z in 𝓝 a, ⟪z.2, (F z).1⟫ = speed G z := by
    filter_upwards [hs, hfeq] with z hz h
    rw [h, euler (hz.differentiableAt (by simp))]
  have hnon : ⟪a.2, (F a).1⟫ ≠ 0 := by
    rw [he.self_of_nhds]
    exact (Real.sqrt_pos.mpr hp).ne'
  have hcan : ∀ᶠ z in 𝓝 a, ∀ v : E × E,
      ⟪z.2, (fderiv ℝ F z v).1⟫ + ⟪(F z).2, v.1⟫ = 0 := by
    filter_upwards [hs, hfeq, eventually_eventually_nhds.mpr he] with z hz hz' he'
    exact canonical_derivative (hF.differentiable (by simp) _)
      (hz.differentiableAt (by simp)) hz' he'
  obtain ⟨Y, τ, hy, hy0, hx, hpair⟩ :=
    exists_launch_chart hF hφ hzero hd hnon hcan
  have ht : Tendsto Y (𝓝 0) (𝓝 a) := hy.continuous.tendsto' _ _ hy0
  have hgood : ∀ᶠ v in 𝓝 (0 : E), 0 < ⟪G (Y v).1 (Y v).2, (Y v).2⟫ ∧
      ∀ u, ⟪(Y v).2, fderiv ℝ (fun w => (Y w).1) v u⟫ = τ u * speed G (Y v) := by
    filter_upwards [ht.eventually hpos, ht.eventually he, hpair] with v hv he' hv'
    refine ⟨hv, fun u => ?_⟩
    rw [hv', he']
  have h := phase_of_chart hy hx hgood
  rw [hy0] at h
  exact h

/-- In a coordinate chart the cometric pairing is the double sum
of the inverse metric coefficients times the two partial derivatives. -/
theorem coordinate_pairing {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪A (gradient f x), gradient f x⟫ =
      ∑ i : Fin d, ∑ j : Fin d, A (EuclideanSpace.single j 1) i *
        fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hc (i : Fin d) : ⟪b i, gradient f x⟫ = fderiv ℝ f x (b i) := by
    rw [real_inner_comm, inner_gradient_left]
  have hrepr : gradient f x = ∑ i, fderiv ℝ f x (b i) • b i := by
    simpa only [hc] using (b.sum_repr' (gradient f x)).symm
  rw [hrepr, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  have he (u : EuclideanSpace ℝ (Fin d)) : ⟪u, b i⟫ = u i := by
    simp only [b, EuclideanSpace.inner_basisFun_real]
  rw [he]
  simp only [b, EuclideanSpace.basisFun_apply]
  ring

end Eikonal

/-- A smooth positive definite cometric on any nonempty open set of a
positive-dimensional Euclidean chart has a smooth real eikonal phase
on a nonempty open subset. The construction uses only the quadratic form,
so the symmetry hypothesis of the cometric can even be dropped. -/
theorem exists_eikonal {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hV : IsOpen V) (hne : V.Nonempty) (hg : ContDiffOn ℝ ∞ G V)
    (_hs : ∀ x ∈ V, ∀ u v, ⟪G x u, v⟫ = ⟪u, G x v⟫)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ ψ W ∧
        ∀ x ∈ W, ⟪G x (gradient ψ x), gradient ψ x⟫ = 1 := by
  obtain ⟨x, hx⟩ := hne
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨p, hne⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  have hsm : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y :=
    (hV.eventually_mem hx).mono fun _ hy => hg.contDiffAt (hV.mem_nhds hy)
  obtain ⟨ψ, hψ⟩ := Eikonal.exists_phase_near (a := (x,p)) hsm (hp x hx p hne)
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp ((hV.eventually_mem hx).and hψ)
  exact ⟨W, fun _ h => (hW h).1, ho, ⟨x, hw⟩, ψ,
    fun _ h => (hW h).2.1.contDiffWithinAt, fun _ h => (hW h).2.2⟩

/-- Global smooth compactly supported amplitude and phase. The eikonal
identity holds on the entire closed support of the nonzero amplitude. -/
theorem exists_eikonal_tests {d : ℕ} {V : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hV : IsOpen V) (hne : V.Nonempty) (hg : ContDiffOn ℝ ∞ G V)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u, v⟫ = ⟪u, G x v⟫)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u, u⟫) :
    ∃ χ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧ (∃ x ∈ V, χ x = 1) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧
      ∀ x ∈ tsupport χ, ⟪G x (gradient ψ x), gradient ψ x⟫ = 1 := by
  obtain ⟨W,hWV,ho,⟨x,hx⟩,f,hf,he⟩ := exists_eikonal hd G hV hne hg hs hp
  obtain ⟨r,hr,hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let c : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ := fun y => c y • f y
  have hc : tsupport c ⊆ W := by rw [c.tsupport_eq]; exact hrW
  have hψ : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport c
    · exact c.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds (hc hz)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport c).isOpen_compl.eventually_mem hz] with y hy
      change y ∉ tsupport c at hy
      simp only [ψ, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  obtain ⟨χ, hχ, hχc, hχs, _, hχx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Metric.ball_mem_nhds x c.rIn_pos)
  have hb : Metric.ball x c.rIn ⊆ W :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall c.rIn_lt_rOut.le)).trans hrW
  refine ⟨χ, ψ, hχs, hχc, (hχ.trans hb).trans hWV, ⟨x,hWV hx,hχx⟩, hψ,
    c.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left c f).trans (hc.trans hWV), ?_⟩
  intro y hy
  have hloc : ψ =ᶠ[𝓝 y] f := by
    filter_upwards [c.eventuallyEq_one_of_mem_ball (hχ hy)] with z hz
    change c z = 1 at hz
    simp only [ψ, hz, one_smul]
  rw [hloc.gradient_eq]
  exact he y (hb (hχ hy))

end Kirchhoff.Weights
