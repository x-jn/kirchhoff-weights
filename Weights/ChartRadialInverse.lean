module

public import Weights.ChartRadialHamilton

/-!
# An inverse chart with star-shaped fibres

Invert the map (x,p) ↦ (x,X(x,p)) near a regular point on the zero
section. Restrict its source to a product with an open ball around zero
so that the whole segment of initial momenta stays in the chart.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Kirchhoff.Weights.Domains.Chart.Characteristics

variable {d : ℕ}

structure InversePatch (X : Phase d → Space d) (V : Set (Space d)) (a : Space d) where
  T : Set (Phase d)
  D : Set (Phase d)
  L : Phase d → Space d
  open_T : IsOpen T
  open_D : IsOpen D
  mem_T : (a,0) ∈ T
  sub_D : D ⊆ V ×ˢ V
  star : ∀ z ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (z.1, r • z.2) ∈ T
  smooth_L : ContDiffOn ℝ ∞ L D
  map_X : ∀ z ∈ T, (z.1,X z) ∈ D
  map_L : ∀ y ∈ D, (y.1,L y) ∈ T
  left : ∀ z ∈ T, L (z.1,X z) = z.2
  right : ∀ y ∈ D, X (y.1,L y) = y.2

variable {X : Phase d → Space d} {V : Set (Space d)} {a : Space d}

theorem exists_inversePatch (hX : ContDiff ℝ ∞ X) (h0 : X (a,0) = a)
    (ho : IsOpen V) (ha : a ∈ V)
    (hker : ∀ v : Phase d, v.1 = 0 → fderiv ℝ X (a,0) v = 0 → v = 0)
    {P : Phase d → Prop} (hp : ∀ᶠ z in 𝓝 (a,(0 : Space d)), P z) :
    ∃ B : InversePatch X V a, ∀ z ∈ B.T, P z := by
  let f : Phase d → Phase d := fun z => (z.1,X z)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk hX
  have hdf := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
    (hX.differentiable (by simp) (a,0)).hasFDerivAt
  have hi : Function.Injective (fderiv ℝ f (a,0)).toLinearMap := by
    intro u v huv
    have h : fderiv ℝ f (a,0) (u-v) = 0 :=
      (map_sub _ u v).trans (sub_eq_zero.mpr huv)
    unfold f at h
    rw [hdf.fderiv] at h
    exact sub_eq_zero.mp (hker _ (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hinv : (fderiv ℝ f (a,0)).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, rfl⟩
  obtain ⟨L,hL⟩ := hinv
  have hd : HasFDerivAt f (L : Phase d →L[ℝ] Phase d) (a,0) := by
    rw [hL]
    exact (hf.differentiable (by simp) _).hasFDerivAt
  have hf0 : ContDiffAt ℝ ∞ f (a,0) := hf.contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hf0.toOpenPartialHomeomorph f hd hn
  have he : (a,(0:Space d)) ∈ e.source := hf0.mem_toOpenPartialHomeomorph_source hd hn
  have hi' : (fderiv ℝ f (a,0)).IsInvertible := ⟨L,hL⟩
  have hv : ∀ᶠ z in 𝓝 (a,(0 : Space d)), f z ∈ V ×ˢ V :=
    hf.continuous.continuousAt.eventually ((ho.prod ho).eventually_mem
      (show f (a,0) ∈ V ×ˢ V from ⟨ha, by change X (a,0) ∈ V; rwa [h0]⟩))
  have hnear := (hf0.continuousAt_fderiv (by simp)).eventually hi'.eventually_nhds
  obtain ⟨U,W,hU,haU,hW,h0W,huw⟩ := mem_nhds_prod_iff'.mp
    ((e.open_source.eventually_mem he).and (hv.and (hnear.and hp)))
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0W)
  let T := U ×ˢ Metric.ball (0 : Space d) r
  have hT : IsOpen T := hU.prod Metric.isOpen_ball
  have hut (z : Phase d) (hz : z ∈ T) :
      z ∈ e.source ∧ f z ∈ V ×ˢ V ∧ (fderiv ℝ f z).IsInvertible ∧ P z :=
    huw (show z ∈ U ×ˢ W from ⟨hz.1,hrW hz.2⟩)
  have hsub : T ⊆ e.source := fun z hz => (hut z hz).1
  have hleft (z : Phase d) (hz : z ∈ T) : e.symm (e z) = z :=
    e.left_inv (hsub hz)
  refine ⟨⟨T, e '' T, fun y => (e.symm y).2, hT, e.isOpen_image_of_subset_source hT hsub,
    ⟨haU,Metric.mem_ball_self hr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun z hz => (hut z hz).2.2.2⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hut z hz).2.1
  · intro z hz t ht
    exact ⟨hz.1,(convex_ball _ _).smul_mem_of_zero_mem (Metric.mem_ball_self hr) hz.2 ht⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨B,hB⟩ := (hut z hz).2.2.1
    have hder : HasFDerivAt e (B : Phase d →L[ℝ] Phase d) (e.symm (e z)) := by
      rw [hleft z hz, hB]
      exact (hf.differentiable (by simp) _).hasFDerivAt
    have hs : ContDiffAt ℝ ∞ e.symm (e z) :=
      e.contDiffAt_symm (e.map_source (hsub hz)) hder hf.contDiffAt
    exact hs.snd.contDiffWithinAt
  · exact fun z hz => ⟨z,hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [hleft z hz]
    exact hz
  · intro z hz
    exact congrArg Prod.snd (hleft z hz)
  · rintro _ ⟨z,hz,rfl⟩
    rw [hleft z hz]
    rfl

namespace InversePatch

variable (B : InversePatch X V a)

theorem d_right (hX : ContDiff ℝ ∞ X) {y : Phase d} (hy : y ∈ B.D) (v : Phase d) :
    fderiv ℝ X (y.1,B.L y) (v.1,fderiv ℝ B.L y v) = v.2 := by
  have hd := (B.smooth_L.contDiffAt (B.open_D.mem_nhds hy)).differentiableAt (by simp)
  have he : (X ∘ fun u => (u.1,B.L u)) =ᶠ[𝓝 y] Prod.snd :=
    (B.open_D.eventually_mem hy).mono B.right
  exact DFunLike.congr_fun
    (((hX.differentiable (by simp) _).hasFDerivAt.comp y
      (hasFDerivAt_fst.prodMk hd.hasFDerivAt)).unique
      (hasFDerivAt_snd.congr_of_eventuallyEq he)) v

theorem d_left (hX : ContDiff ℝ ∞ X) {z : Phase d} (hz : z ∈ B.T) (v : Phase d) :
    fderiv ℝ B.L (z.1,X z) (v.1,fderiv ℝ X z v) = v.2 := by
  have hd := (B.smooth_L.contDiffAt (B.open_D.mem_nhds (B.map_X _ hz))).differentiableAt
    (by simp)
  have he : (B.L ∘ fun u => (u.1,X u)) =ᶠ[𝓝 z] Prod.snd :=
    (B.open_T.eventually_mem hz).mono B.left
  exact DFunLike.congr_fun
    ((hd.hasFDerivAt.comp z (hasFDerivAt_fst.prodMk
      (hX.differentiable (by simp) z).hasFDerivAt)).unique
      (hasFDerivAt_snd.congr_of_eventuallyEq he)) v

end InversePatch

end Kirchhoff.Weights.Domains.Chart.Characteristics
