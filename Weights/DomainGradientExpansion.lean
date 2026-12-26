module

public import Weights.DomainSmoothField
public import Weights.DomainTestFields
public import Weights.DomainCoordinate

/-!
# The gradient of a chart test is a finite sum of test fields
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

theorem gradient_repr {d : ℕ} (f : Space d → ℝ) (y : Space d) :
    _root_.gradient f y = ∑ j, partialD j f y • dir j :=
  grad₂_repr (fun z : Space d × Space d => f z.2) (y,y)

namespace Cometric

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  (g : Cometric d M)
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]

omit [MeasurableSpace M] [BorelSpace M] in
theorem grad_extend (i : M) (φ : Test (coords d i).target) (p : M) :
    g.grad (extend (coords d i) φ.f) p =
      ∑ j, vectorExtend (coords d i) (g.column i j (φ.der j)) p := by
  let e := coords d i
  by_cases hp : p ∈ e.source
  · have he : ContMDiffOn 𝓘(ℝ, Space d) 𝓘(ℝ, Space d) ∞ e e.source := contMDiffOn_chart
    have hnear : inCoords d i (extend e φ.f) =ᶠ[𝓝 (e p)] φ.f := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with y hy
      exact extend_symm e hy φ.f
    have hg : _root_.gradient (inCoords d i (extend e φ.f)) (e p) = _root_.gradient φ.f (e p) := by
      unfold _root_.gradient
      rw [hnear.fderiv_eq]
    rw [g.grad_at (smooth_extend e he φ) i p hp,hg,gradient_repr,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,vectorExtend,indicator_of_mem hp]
    rfl
  · have h : p ∉ tsupport (extend e φ.f) := mt (fun h => inside_extend e φ h) hp
    rw [g.grad_zero h]
    exact (Finset.sum_eq_zero (fun j _ => indicator_of_notMem hp _)).symm

def gradientTest (i : M) (φ : Test (coords d i).target) : Fields d ν :=
  ∑ j, g.testField ν i j (φ.der j)

theorem gradientTest_ae (i : M) (φ : Test (coords d i).target) :
    g.grad (extend (coords d i) φ.f) =ᵐ[ν] g.gradientTest ν i φ := by
  filter_upwards [ae_all_iff.mpr (fun j => g.testField_ae ν i j (φ.der j)),
    Lp.coeFn_finsetSum Finset.univ (fun j => g.testField ν i j (φ.der j))] with p hp hp'
  rw [g.grad_extend,gradientTest,hp',Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (hp j).symm

end Cometric

end Kirchhoff.Weights.Domains.Chart
