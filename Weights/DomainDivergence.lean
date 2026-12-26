module

public import Weights.DomainWeakChart
public import Weights.DomainGradientExpansion

/-!
# The chart Green identity for arbitrary finite-energy vectors

The gradient of a compact test is a finite sum of the coordinate
test fields. Its negative Laplacian is minus the sum of their
divergences. These identities use the actual chart and volume.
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

def lapTest (i : M) (φ : Test (coords d i).target) : Test (coords d i).target :=
  testImage (coords d i).open_target (g.smooth i) (g.smooth_drift i) φ

omit [SecondCountableTopology M] [T2Space M] [MeasurableSpace M]
    [BorelSpace M] [IsManifold 𝓘(ℝ, Space d) ∞ M] in
theorem lapTest_extend (i : M) (φ : Test (coords d i).target) (p : M) :
    extend (coords d i) (g.lapTest i φ).f p =
      -∑ j, extend (coords d i) (g.divTest i j (φ.der j)).f p := by
  by_cases hp : p ∈ (coords d i).source
  · simp only [extend_apply _ hp]
    exact expression_eq_divergence (g.ρ i)
      (g.symm i _ ((coords d i).map_source hp)) φ.f
  · simp only [extend_zero _ hp,Finset.sum_const_zero,neg_zero]

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M] [T2Space M] in
theorem lapTest_value (i : M) (φ : Test (coords d i).target) :
    testVal (coords d i) ν (g.lapTest i φ) =
      -∑ j, testVal (coords d i) ν (g.divTest i j (φ.der j)) := by
  let v := fun j => testVal (coords d i) ν (g.divTest i j (φ.der j))
  apply Lp.ext
  filter_upwards [testVal_ae (coords d i) ν (g.lapTest i φ),
    ae_all_iff.mpr (fun j => testVal_ae (coords d i) ν (g.divTest i j (φ.der j))),
    Lp.coeFn_finsetSum Finset.univ v, Lp.coeFn_neg (∑ j,v j)] with p hp he hs hn
  change _ = (-(∑ j,v j)) p
  rw [hp,g.lapTest_extend,hn,Pi.neg_apply,hs,Finset.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => (he j).symm)

variable {g ν} {u : Lp ℝ 2 ν} {v : Fields d ν}

theorem Weak.green (hv : g.Weak ν u v) (i : M) (φ : Test (coords d i).target) :
    ⟪v,g.gradientTest ν i φ⟫ = ⟪u,testVal (coords d i) ν (g.lapTest i φ)⟫ := by
  rw [gradientTest,g.lapTest_value,inner_neg_right,inner_sum,inner_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hv i j (φ.der j)

theorem weak_test (hν : g.IsVolume ν) (i : M) (φ : Test (coords d i).target) :
    g.Weak ν (testVal (coords d i) ν φ) (g.gradientTest ν i φ) :=
  weak_of_smooth hν (smooth_extend (coords d i) contMDiffOn_chart φ)
    (testVal_ae (coords d i) ν φ).symm (g.gradientTest_ae ν i φ)

end Cometric

end Kirchhoff.Weights.Domains.Chart
