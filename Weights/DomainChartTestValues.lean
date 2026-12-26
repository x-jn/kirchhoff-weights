module

public import Weights.DomainManifoldLift
public import Weights.ChartFrame

/-!
# Scalar chart tests separate the ambient real L² space
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  (e : OpenPartialHomeomorph M (Space d)) (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

theorem memLp_test_extend (φ : Test e.target) : MemLp (extend e φ.f) 2 ν :=
  (memLp_extend_iff e ν).mpr (memLp_chartMeasure e ν φ.smooth.continuous φ.compact φ.inside 2)

def testVal (φ : Test e.target) : Lp ℝ 2 ν := (memLp_test_extend e ν φ).toLp _

theorem testVal_ae (φ : Test e.target) : (testVal e ν φ : M → ℝ) =ᵐ[ν] extend e φ.f :=
  (memLp_test_extend e ν φ).coeFn_toLp

theorem inner_testVal (u : Lp ℝ 2 ν) (φ : Test e.target) :
    ⟪u,testVal e ν φ⟫ = ∫ y, φ.f y * restrictData e ν u y ∂chartMeasure e ν :=
  inner_extend e u _ (testVal_ae e ν φ)

theorem chart_ae_zero_of_inner_testVal {u : Lp ℝ 2 ν}
    (h : ∀ φ : Test e.target, ⟪u,testVal e ν φ⟫ = 0) :
    ∀ᵐ p ∂ν, p ∈ e.source → u p = 0 := by
  have hi := locallyIntegrableOn_of_memLp e.open_target
    (μ := chartMeasure e ν) (fun _ hk hs => chartMeasure_compact_lt_top e ν hk hs)
    (restrictData e ν u) (Lp.memLp _)
  have hz := ae_eq_zero_of_integral_test_mul_eq_zero e.open_target hi
    (fun φ => (inner_testVal e ν u φ).symm.trans (h φ))
  filter_upwards [ae_in_chart hz,ae_in_chart (restrictData_ae e ν u)] with p hp hp' hs
  have he := hp hs (e.map_source hs)
  rw [hp' hs,comp_apply,e.left_inv hs] at he
  exact he

theorem eq_zero_of_inner_testVal [SecondCountableTopology M] [ChartedSpace (Space d) M]
    {u : Lp ℝ 2 ν}
    (h : ∀ i : M, ∀ φ : Test (chartAt (Space d) i).target, ⟪u,testVal (chartAt (Space d) i) ν φ⟫ = 0) :
    u = 0 := by
  have hz : ∀ᵐ p ∂ν, u p = 0 :=
    ae_of_local (W := fun i => (chartAt (Space d) i).source)
      (fun p => (chartAt (Space d) p).open_source.mem_nhds (mem_chart_source _ _))
      (fun i => chart_ae_zero_of_inner_testVal (chartAt (Space d) i) ν (h i))
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 ν).symm
  exact hz

end Kirchhoff.Weights.Domains.Chart
