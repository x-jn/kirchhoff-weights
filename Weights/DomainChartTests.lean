module

public import Weights.DomainDensity

/-!
# Graph powers and compact tests in one coordinate chart
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}

theorem expression_support (G : Space d → Space d →L[ℝ] Space d)
    (b : Space d → Space d) (f : Space d → ℝ) :
    tsupport (expression G b f) ⊆ tsupport f := by
  refine closure_minimal (support_subset_iff'.mpr ?_) (isClosed_tsupport _)
  intro x hx
  have h₁ (i : Fin d) : partialD i f x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir i) h) hx)
  have h₂ (i j : Fin d) : partialD j (partialD i f) x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir i)
      (tsupport_fderiv_apply_subset ℝ (dir j) h)) hx)
  simp [expression, h₁, h₂]

theorem expression_zero_of_eventually {x : Space d} {f : Space d → ℝ}
    (hf : f =ᶠ[𝓝 x] 0) : expression G b f x = 0 := by
  have hx : x ∉ tsupport f := by
    intro hx
    obtain ⟨y,hh,hy⟩ := mem_closure_iff_nhds.mp hx _ hf
    exact hy hh
  exact image_eq_zero_of_notMem_tsupport (mt (fun h => expression_support G b f h) hx)

theorem expression_congr {x : Space d} {f g : Space d → ℝ}
    (h : f =ᶠ[𝓝 x] g) : expression G b f x = expression G b g x := by
  have h₁ (i : Fin d) : partialD i f =ᶠ[𝓝 x] partialD i g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [partialD, partialD, hy]
  have h₂ (i j : Fin d) : partialD j (partialD i f) x = partialD j (partialD i g) x := by
    exact congrArg (fun D : Space d →L[ℝ] ℝ => D (dir j)) ((h₁ i).fderiv_eq (𝕜 := ℝ))
  simp only [expression, h₂, fun i => (h₁ i).eq_of_nhds]

theorem smooth_expression (ho : IsOpen V) (hg : ContDiffOn ℝ ∞ G V)
    (hb : ContDiffOn ℝ ∞ b V) (φ : Test V) :
    ContDiff ℝ ∞ (expression G b φ.f) := by
  have h₁ : ContDiffOn ℝ ∞
      (fun x => ∑ i, ∑ j, G x (dir j) i * partialD j (partialD i φ.f) x) V := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.fun_comp_contDiffOn
      (hg.clm_apply (contDiffOn_const (c := dir j)))).mul
        ((φ.der i).der j).smooth.contDiffOn
  have h₂ : ContDiffOn ℝ ∞ (fun x => ∑ i, b x i * partialD i φ.f x) V := by
    refine ContDiffOn.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.fun_comp_contDiffOn hb).mul
      (φ.der i).smooth.contDiffOn
  have hi : ContDiffOn ℝ ∞ (expression G b φ.f) V := h₁.neg.sub h₂
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ V
  · exact hi.contDiffAt (ho.mem_nhds hx)
  have h : x ∉ tsupport (expression G b φ.f) :=
    mt (fun h => φ.inside (expression_support G b φ.f h)) hx
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

def testImage (ho : IsOpen V) (hg : ContDiffOn ℝ ∞ G V)
    (hb : ContDiffOn ℝ ∞ b V) (φ : Test V) : Test V where
  f := expression G b φ.f
  smooth := smooth_expression ho hg hb φ
  compact := φ.compact.of_isClosed_subset (isClosed_tsupport _) (expression_support G b φ.f)
  inside := (expression_support G b φ.f).trans φ.inside

variable {ν : Measure (Space d)}

/-- Local distributional form of all iterates in the chart. -/
def WeakTower (ν : Measure (Space d)) (V : Set (Space d))
    (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d)
    (u : ℕ → Lp ℝ 2 ν) : Prop :=
  ∀ k, ∀ φ : Test V, (∫ y, φ.f y * u (k+1) y ∂ν) = ∫ y, expression G b φ.f y * u k y ∂ν

theorem WeakTower.shift {u : ℕ → Lp ℝ 2 ν} (hu : WeakTower ν V G b u) :
    WeakTower ν V G b (fun j => u (j+1)) :=
  fun k => hu (k+1)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ρ : Measure M} {A : Lp ℝ 2 ρ →ₗ.[ℝ] Lp ℝ 2 ρ}

def restrictData (e : OpenPartialHomeomorph M (Space d)) (ρ : Measure M) :
    Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 (chartMeasure e ρ) :=
  (embed e ρ).toContinuousLinearMap.adjoint

theorem restrictData_inner (e : OpenPartialHomeomorph M (Space d)) (ρ : Measure M)
    (u : Lp ℝ 2 ρ) (v : Lp ℝ 2 (chartMeasure e ρ)) :
    ⟪restrictData e ρ u, v⟫ = ⟪u,embed e ρ v⟫ := by
  rw [restrictData, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem restrictData_ae (e : OpenPartialHomeomorph M (Space d)) (ρ : Measure M)
    (u : Lp ℝ 2 ρ) :
    (restrictData e ρ u : Space d → ℝ) =ᵐ[chartMeasure e ρ] (u ∘ e.symm) := by
  have hm : MemLp (u : M → ℝ) 2 ((chartMeasure e ρ).map e.symm) := by
    rw [map_symm_chartMeasure]
    exact (Lp.memLp u).restrict _
  let h := hm.comp_of_map (chart_symm_aemeasurable e ρ)
  let v := h.toLp (u ∘ e.symm)
  have hv : (v : Space d → ℝ) =ᵐ[chartMeasure e ρ] (u ∘ e.symm) := h.coeFn_toLp
  have he : restrictData e ρ u = v := by
    apply ext_inner_right ℝ
    intro w
    rw [restrictData_inner, ← (embed e ρ).inner_map_map v w, L2.inner_def, L2.inner_def]
    have hv' := (embed_ae e ρ v).trans (extend_congr e ρ hv)
    apply integral_congr_ae
    filter_upwards [hv', embed_ae e ρ w] with y hy hw
    by_cases hys : y ∈ e.source
    · rw [hy, extend_apply e hys, comp_apply, e.left_inv hys]
    · rw [hw, extend_zero e hys, inner_zero_right, inner_zero_right]
  rwa [he]

omit [TopologicalSpace M] [BorelSpace M] in
theorem graph_symmetry (hA : IsSelfAdjoint A) {u v x y : Lp ℝ 2 ρ}
    (hu : (u,v) ∈ A.graph) (hx : (x,y) ∈ A.graph) : ⟪v,x⟫ = ⟪u,y⟫ := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
  obtain ⟨i,hi,hi'⟩ := A.mem_graph_iff.mp hu
  obtain ⟨j,hj,hj'⟩ := A.mem_graph_iff.mp hx
  rw [← show (i : Lp ℝ 2 ρ) = u from hi, ← show A i = v from hi',
    ← show (j : Lp ℝ 2 ρ) = x from hj, ← show A j = y from hj']
  exact h i j

theorem inner_extend (e : OpenPartialHomeomorph M (Space d)) (u v : Lp ℝ 2 ρ)
    {f : Space d → ℝ} (hv : (v : M → ℝ) =ᵐ[ρ] extend e f) :
    ⟪u,v⟫ = ∫ y, f y * restrictData e ρ u y ∂chartMeasure e ρ := by
  obtain ⟨w,hw,rfl⟩ := exists_embed_of_ae e ρ f v hv
  rw [← restrictData_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  simp only [RCLike.inner_apply, hy, conj_trivial]

theorem weakTower_of_graph (hA : IsSelfAdjoint A) {e : OpenPartialHomeomorph M (Space d)}
    (hL : ExtendsExpression A e G b) (u : ℕ → Lp ℝ 2 ρ)
    (hu : ∀ k, (u k, u (k+1)) ∈ A.graph) :
    WeakTower (chartMeasure e ρ) e.target G b (fun k => restrictData e ρ (u k)) := by
  intro k φ
  obtain ⟨x,y,hx,hy,hxy⟩ := hL φ
  exact (inner_extend e (u (k+1)) x hx).symm.trans
    ((graph_symmetry hA (hu k) hxy).trans (inner_extend e (u k) y hy))

end Kirchhoff.Weights.Domains.Chart
