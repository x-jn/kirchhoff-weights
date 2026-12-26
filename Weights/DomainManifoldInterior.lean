module

public import Weights.DomainPatchRegularizer
public import Weights.DomainManifoldLift
public import Weights.DomainChartPointwise
public import Weights.ChartRadial
public import Weights.DomainCometric

/-!
# Smooth interior representatives on a manifold

The theorem uses the self-adjoint realization only on compact tests in
each chart and the expression of the volume there. No completeness or
compactness condition on the manifold is required.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}

def LocalExpression (A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν)
    (e : OpenPartialHomeomorph M (Space d)) : Prop :=
  ∃ (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d) (ρ : Space d → ℝ),
    ContDiffOn ℝ ∞ G e.target ∧ ContDiffOn ℝ ∞ b e.target ∧
    (∀ z ∈ e.target, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫) ∧
    (∀ z ∈ e.target, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫) ∧
    ContinuousOn ρ e.target ∧ (∀ y ∈ e.target, 0 < ρ y) ∧
    (chartMeasure e ν).restrict e.target =
      (volume.restrict e.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧
    ExtendsExpression A e G b

theorem LocalExpression.relativelyDense [ν.IsOpenPosMeasure] {e : OpenPartialHomeomorph M (Space d)}
    (h : LocalExpression A e) (hA : IsSelfAdjoint A) (hd : 0 < d) (hne : e.source.Nonempty) :
    RelativelyDense (frequencySpectrum A) := by
  obtain ⟨G,b,_,hg,_,hs,hp,_,_,_,hL⟩ := h
  exact manifold_relativelyDense hA hd e hne hg hs hp hL

variable [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
  [ChartedSpace (Space d) M] [IsManifold 𝓘(ℝ, Space d) ∞ M]

theorem LocalExpression.localSmooth (hA : IsSelfAdjoint A) (p : M)
    (h : LocalExpression A (chartAt (Space d) p)) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ Nonempty (LocalSmooth d A W) := by
  let e := chartAt (Space d) p
  have hmem : p ∈ e.source := mem_chart_source (Space d) p
  obtain ⟨G,b,ρ,hg,hb,hs,hp,hc,hpρ,hν,hL⟩ := h
  obtain ⟨R⟩ := exists_radial G e.open_target (e.map_source hmem) hg hs hp
  obtain ⟨P⟩ := Patch.exists_patch R hg hp
  obtain ⟨H⟩ := P.regularizer hA hL hg hb hs hp hc hpρ hν
  have he : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e e.source :=
    contMDiffOn_chart (x := p)
  exact ⟨e.source ∩ e ⁻¹' P.U, e.isOpen_inter_preimage P.open_U, ⟨hmem,P.mem_U⟩,
    ⟨LocalSmooth.ofChart hA hL he H⟩⟩

theorem manifold_regularizer [SecondCountableTopology M] (hA : IsSelfAdjoint A)
    (h : ∀ p : M, LocalExpression A (chartAt (Space d) p)) :
    Nonempty (LocalSmooth d A univ) := by
  choose W ho hm hL using fun p => LocalExpression.localSmooth hA p (h p)
  exact ⟨LocalSmooth.glue ho hm (fun p => Classical.choice (hL p))⟩

namespace LocalSmooth

variable (L : LocalSmooth d A univ)

omit [BorelSpace M] [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem value_ae {u : ℕ → Lp ℝ 2 ν} (hu : InGraph A u) :
    L.value u =ᵐ[ν] u 0 :=
  (L.ae u hu).mono (fun _ h => h (mem_univ _))

omit [BorelSpace M] [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem smooth_value {u : ℕ → Lp ℝ 2 ν} (hu : InGraph A u) :
    ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (L.value u) := by
  have h := L.smooth (J := univ) (fun j _ => u j) (fun _ _ => hu) (fun _ => contDiffOn_const)
  have hm : ContMDiff 𝓘(ℝ, Space d) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) ∞
      (fun x : M => ((0 : ℝ),x)) := contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp (h.comp hm.contMDiffOn (fun _ _ => ⟨mem_univ _,mem_univ _⟩))

theorem expression_value {G : Space d → Space d →L[ℝ] Space d}
    {b : Space d → Space d} (i : M)
    (hA : IsSelfAdjoint A) (hL : ExtendsExpression A (coords d i) G b)
    (hg : ContDiffOn ℝ ∞ G (coords d i).target) (hb : ContDiffOn ℝ ∞ b (coords d i).target)
    {u : ℕ → Lp ℝ 2 ν} (hu : InGraph A u) {x : Space d} (hx : x ∈ (coords d i).target) :
    expression G b (inCoords d i (L.value u)) x =
      inCoords d i (L.value (fun j => u (j+1))) x := by
  have hv : InGraph A (fun j => u (j+1)) := fun j => hu (j+1)
  exact pointwise_expression hA hL hg hb (hu 0) (coords d i).open_target Subset.rfl
    (ae_chart_of_ae (L.value_ae hu) _) (ae_chart_of_ae (L.value_ae hv) _)
    (smooth_inCoords (L.smooth_value hu) _) (smooth_inCoords (L.smooth_value hv) _).continuousOn hx

end LocalSmooth

end Kirchhoff.Weights.Domains.Chart
