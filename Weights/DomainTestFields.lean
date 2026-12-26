module

public import Weights.DomainMovingFrame
public import Weights.DomainChartVector
public import Weights.DomainManifoldLift

/-!
# Compactly supported vector tests in the measurable frames

The tests are scalar multiples of metric gradients of coordinate
functions. Their pairings characterize L² vector fields uniquely.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

def column (i : M) (j : Fin d) (φ : Test (coords d i).target) (y : Space d) : Space d :=
  φ.f y • g.frame i y (dir j)

theorem memLp_column (i : M) (j : Fin d) (φ : Test (coords d i).target) :
    MemLp (g.column i j φ) 2 (chartMeasure (coords d i) ν) :=
  memLp_test_smul (fun _ hk hs => chartMeasure_compact_lt_top _ _ hk hs) _
    (g.frame_column ν i (dir j)) (g.frame_norm i continuousOn_const) φ 2

def testField (i : M) (j : Fin d) (φ : Test (coords d i).target) : Fields d ν :=
  vectorVal (coords d i) ν (g.memLp_column ν i j φ)

theorem testField_ae (i : M) (j : Fin d) (φ : Test (coords d i).target) :
    (g.testField ν i j φ : M → Space d) =ᵐ[ν] vectorExtend (coords d i) (g.column i j φ) :=
  vectorVal_ae (coords d i) ν (g.memLp_column ν i j φ)

theorem inner_testField (v : Fields d ν) (i : M) (j : Fin d) (φ : Test (coords d i).target) :
    ⟪v,g.testField ν i j φ⟫ = ∫ y, φ.f y *
      ⟪g.frame i y (dir j),v ((coords d i).symm y)⟫ ∂chartMeasure (coords d i) ν := by
  rw [testField, inner_vectorVal]
  simp only [column, real_inner_smul_left]

theorem chart_ae_zero_of_inner_testField {v : Fields d ν} (i : M)
    (h : ∀ j, ∀ φ : Test (coords d i).target, ⟪v,g.testField ν i j φ⟫ = 0) :
    ∀ᵐ p ∂ν, p ∈ (coords d i).source → v p = 0 := by
  let e := coords d i
  have hz := ae_eq_zero_of_memLp_frame_test e.open_target
    (fun _ hk hs => chartMeasure_compact_lt_top e ν hk hs)
    (v ∘ e.symm) (memLp_vector_coords e ν v)
    (g.frame i) (g.frame_surjective i) (fun j => g.frame_column ν i (dir j))
    (fun _ => g.frame_norm i continuousOn_const)
    (fun j φ => (g.inner_testField ν v i j φ).symm.trans (h j φ))
  filter_upwards [ae_in_chart hz] with p hp hs
  have he := hp hs (e.map_source hs)
  rwa [comp_apply,e.left_inv hs] at he

theorem eq_zero_of_inner_testField {v : Fields d ν}
    (h : ∀ i j, ∀ φ : Test (coords d i).target, ⟪v,g.testField ν i j φ⟫ = 0) :
    v = 0 := by
  have hz : ∀ᵐ p ∂ν, v p = 0 :=
    ae_of_local (W := fun i => (coords d i).source)
      (fun p => (coords d p).open_source.mem_nhds (mem_chart_source _ _))
      (fun i => g.chart_ae_zero_of_inner_testField ν i (h i))
  apply Lp.ext
  exact EventuallyEq.trans hz (Lp.coeFn_zero (Space d) 2 ν).symm

end Cometric

end Kirchhoff.Weights.Domains.Chart
