module

public import Weights.DomainVolume
public import Weights.DomainTangentGradient
public import Weights.DomainManifoldCompact
public import Weights.DomainManifoldDynamics

/-!
# Canonical operators of a smooth Riemannian tangent bundle

Both operators use the volume of the given metric. No completeness
of the Riemannian metric and no boundary trace are assumed.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace


open Bundle

namespace Riemannian

variable {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Space d) ∞ (Space d)
    (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

variable (d M) in
abbrev cometric := (tangentMetric d M).cometric

variable (d M) in
abbrev canonicalVolume : Measure M := (cometric d M).riemannianVolume

omit [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem density_formula (i : M) {x : Space d} (hx : x ∈ (coords d i).target) :
    (cometric d M).ρ i x = Real.sqrt (LinearMap.det ((tangentMetric d M).G i x).toLinearMap) :=
  (tangentMetric d M).density_eq_sqrt_det i x hx

variable (d M) in
abbrev operator (b : Boundary) := (cometric d M).laplacian (canonicalVolume d M) b

variable (d M) in
theorem selfAdjoint (b : Boundary) : IsSelfAdjoint (operator d M b) :=
  Cometric.laplacian_selfAdjoint (cometric d M).isVolume_riemannianVolume b

variable (d M) in
theorem nonnegative (b : Boundary) : OperatorNonnegative (operator d M b) :=
  Cometric.laplacian_nonnegative (cometric d M).isVolume_riemannianVolume b

variable (M) in
theorem relativelyDense [Nonempty M] (hd : 0 < d) (b : Boundary) :
    RelativelyDense (frequencySpectrum (operator d M b)) :=
  Cometric.laplacian_relativelyDense hd (cometric d M).isVolume_riemannianVolume b

variable {J : Set ℝ} {u v a w : ℝ → Lp ℝ 2 (canonicalVolume d M)}
  {F V B W : ℝ × M → ℝ}

omit [T2Space M] [BorelSpace M] in
theorem pointwise
    (h : (cometric d M).PointwiseKirchhoff (canonicalVolume d M) J u v a w F V B W)
    {t : ℝ} (ht : t ∈ J) :
    Integrable (fun y => ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2)
      (canonicalVolume d M) ∧
    ∀ p : M, B (t,p) + 2 * W (t,p) +
      (1 + ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖ ^ 2 ∂canonicalVolume d M) *
        (cometric d M).positiveLap (fun z => F (t,z)) p = 0 := by
  have hm : ContMDiff 𝓘(ℝ, Space d) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) ∞
      (fun x : M => (t,x)) := contMDiff_const.prodMk contMDiff_id
  have hf : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ (fun p => F (t,p)) :=
    contMDiffOn_univ.mp (h.1.comp hm.contMDiffOn (fun _ _ => ⟨ht,mem_univ _⟩))
  have hn := funext (gradient_norm_sq hf)
  rw [← hn]
  obtain ⟨_,_,_,_,hi,_,he⟩ := h.2.2.2.2 t ht
  refine ⟨hi,fun p => ?_⟩
  have hp : p ∈ (coords d p).source := mem_chart_source _ _
  have he' := he p _ ((coords d p).map_source hp)
  rw [(coords d p).left_inv hp] at he'
  exact he'

end Riemannian

end Kirchhoff.Weights.Domains.Chart
