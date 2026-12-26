module

public import Weights.DomainManifoldGradient
public import Weights.DomainDivergence
public import Weights.DomainWeakRegular

/-!
# Compact smooth core and dense inclusion

Both form domains contain every chart test. The compactly supported
smooth functions have exactly their ordinary metric gradients in the
weak graph. Taking the closure gives the first Sobolev space with zero
boundary condition, even for an incomplete metric.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  {g : Cometric d M}
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [IsFiniteMeasureOnCompacts ν]

theorem testGraph_iff (hν : g.IsVolume ν) (p : FieldPair d ν) :
    p ∈ g.testGraph ν ↔ ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F ∧
      HasCompactSupport F ∧ F =ᵐ[ν] scalarPart d ν p ∧ g.grad F =ᵐ[ν] fieldPart d ν p := by
  constructor
  · rintro ⟨h, F, hF, hc, he⟩
    exact ⟨F,hF,hc,he,(show g.Weak ν (scalarPart d ν p) (fieldPart d ν p) from h).grad_ae
      hν hF he⟩
  · rintro ⟨F,hF,hc,he,he'⟩
    exact ⟨weak_of_smooth hν hF he he',F,hF,hc,he⟩

theorem testGraph_smooth (hν : g.IsVolume ν) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) (hc : HasCompactSupport F) :
    ∃ p ∈ g.testGraph ν, F =ᵐ[ν] scalarPart d ν p ∧ g.grad F =ᵐ[ν] fieldPart d ν p := by
  have hu : MemLp F 2 ν := hF.continuous.memLp_of_hasCompactSupport hc
  have hv := g.memLp_grad ν hF hc
  let p : FieldPair d ν := WithLp.toLp 2 (hu.toLp F,hv.toLp (g.grad F))
  refine ⟨p, (testGraph_iff hν p).mpr ?_,hu.coeFn_toLp.symm,hv.coeFn_toLp.symm⟩
  exact ⟨F,hF,hc,hu.coeFn_toLp.symm,hv.coeFn_toLp.symm⟩

def testInEnergy (hν : g.IsVolume ν) (b : Boundary)
    (i : M) (φ : Test (coords d i).target) : g.Energy ν b :=
  ⟨WithLp.toLp 2 (testVal (coords d i) ν φ,g.gradientTest ν i φ),
    g.testGraph_le_form ν b ⟨weak_test hν i φ,extend (coords d i) φ.f,
      smooth_extend _ contMDiffOn_chart φ,compact_extend _ φ,(testVal_ae _ _ φ).symm⟩⟩

theorem inclusion_dense (hν : g.IsVolume ν) (b : Boundary) : DenseRange (g.inclusion ν b) := by
  let W := (g.inclusion ν b).toLinearMap.range
  have hz : Wᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu => eq_zero_of_inner_testVal ν
      (d := d) (fun i φ => ?_)
    exact (W.mem_orthogonal' u).mp hu _ ⟨testInEnergy hν b i φ,rfl⟩
  change Dense (W : Set (Lp ℝ 2 ν))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hz, Submodule.bot_orthogonal_eq_top]

end Cometric

end Kirchhoff.Weights.Domains.Chart
