module

public import Weights.DomainRiemannianVolume
public import Weights.DomainChartTestValues
public import Weights.DomainTestFields
public import Weights.ChartWeak

/-!
# Weak gradients on the entire manifold

The divergence test in chart i pairs the unknown gradient with the
j-th coordinate covector times an arbitrary scalar test.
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

def divTest (i : M) (j : Fin d) (φ : Test (coords d i).target) : Test (coords d i).target :=
  divergenceTestImage (coords d i).open_target (g.smooth i) (g.smooth_density i)
    (g.pos_density i) j φ

/-- Distributional Riemannian gradient in orthonormal components. -/
def Weak (u : Lp ℝ 2 ν) (v : Fields d ν) : Prop :=
  ∀ i j, ∀ φ : Test (coords d i).target,
    ⟪v,g.testField ν i j φ⟫ = -⟪u,testVal (coords d i) ν (g.divTest i j φ)⟫

variable {g ν} {u : Lp ℝ 2 ν} {v w : Fields d ν}

theorem Weak.unique (hv : g.Weak ν u v) (hw : g.Weak ν u w) : v = w := by
  apply sub_eq_zero.mp
  apply g.eq_zero_of_inner_testField ν
  intro i j φ
  rw [inner_sub_left,hv i j φ,hw i j φ,sub_self]

theorem weak_chart_iff :
    g.Weak ν u v ↔ ∀ i j, ∀ φ : Test (coords d i).target,
      (∫ y, φ.f y * ⟪g.frame i y (dir j),v ((coords d i).symm y)⟫
        ∂chartMeasure (coords d i) ν) =
      -(∫ y, restrictData (coords d i) ν u y * divergenceTest (g.G i) (g.ρ i) j φ.f y
        ∂chartMeasure (coords d i) ν) := by
  unfold Weak
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun φ => ?_
  rw [inner_testField,inner_testVal]
  have he : (∫ y, (g.divTest i j φ).f y * restrictData (coords d i) ν u y
      ∂chartMeasure (coords d i) ν) =
      (∫ y, restrictData (coords d i) ν u y * divergenceTest (g.G i) (g.ρ i) j φ.f y
        ∂chartMeasure (coords d i) ν) :=
    integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [he]

def component (g : Cometric d M) (i : M) (j : Fin d) (F : M → ℝ) (y : Space d) : ℝ :=
  ⟪g.G i y (dir j), _root_.gradient (inCoords d i F) y⟫

variable {F : M → ℝ}

omit [SecondCountableTopology M] [T2Space M] [IsFiniteMeasureOnCompacts ν] in
theorem chart_component (hν : g.IsVolume ν) (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hu : F =ᵐ[ν] u) (i : M) (j : Fin d) (φ : Test (coords d i).target) :
    (∫ y, φ.f y * g.component i j F y ∂chartMeasure (coords d i) ν) =
      -(∫ y, restrictData (coords d i) ν u y * divergenceTest (g.G i) (g.ρ i) j φ.f y
        ∂chartMeasure (coords d i) ν) := by
  refine (chart_by_parts (coords d i).open_target (g.smooth i) (g.smooth_density i)
    (g.pos_density i) (hν i) (smooth_inCoords hF i) j φ).trans ?_
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ae_chart_of_ae hu (coords d i),ae_target (coords d i) ν] with y hy hy'
  exact congrArg (· * divergenceTest (g.G i) (g.ρ i) j φ.f y) (hy hy')

theorem weak_of_smooth (hν : g.IsVolume ν) (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F)
    (hu : F =ᵐ[ν] u) (hv : g.grad F =ᵐ[ν] v) : g.Weak ν u v := by
  apply weak_chart_iff.mpr
  intro i j φ
  refine Eq.trans ?_ (chart_component hν hF hu i j φ)
  apply integral_congr_ae
  have he := ae_in_source (e := coords d i) (P := fun x => g.grad F x = v x)
    (hv.mono fun _ hx _ => hx)
  filter_upwards [he,ae_target (coords d i) ν] with y hy hy'
  rw [← hy,g.grad_symm hF i y hy',g.frame_pair i y hy']
  rfl

end Cometric

end Kirchhoff.Weights.Domains.Chart
