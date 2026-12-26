module

public import Weights.DomainManifoldLaplacian
public import Weights.DomainTrajectory

/-!
# The pointwise Kirchhoff equation in every preferred chart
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
  [MeasurableSpace M] (ν : Measure M)

/-- The same fields and initial values are used in every chart. The strain
is computed on the entire manifold with the Riemannian volume. -/
def PointwiseKirchhoff (J : Set ℝ) (u v a w : ℝ → Lp ℝ 2 ν) (F V B W : ℝ × M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞ F (J ×ˢ univ) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞ V (J ×ˢ univ) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞ B (J ×ˢ univ) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space d)) 𝓘(ℝ, ℝ) ∞ W (J ×ˢ univ) ∧
  ∀ t ∈ J,
    (fun p => F (t,p)) =ᵐ[ν] u t ∧ (fun p => V (t,p)) =ᵐ[ν] v t ∧
    (fun p => B (t,p)) =ᵐ[ν] a t ∧ (fun p => W (t,p)) =ᵐ[ν] w t ∧
    Integrable (fun y => ‖g.grad (fun z => F (t,z)) y‖ ^ 2) ν ∧
    (∀ p, HasDerivWithinAt (fun s => F (s,p)) (V (t,p)) J t ∧
      HasDerivWithinAt (fun s => V (s,p)) (B (t,p)) J t) ∧
    ∀ i, ∀ x ∈ (coords d i).target,
      B (t,(coords d i).symm x) + 2 * W (t,(coords d i).symm x) +
      (1 + ∫ y, ‖g.grad (fun z => F (t,z)) y‖ ^ 2 ∂ν) * g.negLap i (fun z => F (t,z)) x = 0

variable {g ν} [T2Space M] [BorelSpace M] [IsFiniteMeasureOnCompacts ν]
  {b : Boundary} {J : Set ℝ}

/-- A strong equation in the graph tower has a single jointly smooth
pointwise realization. -/
theorem pointwise_of_graph (hν : g.IsVolume ν) (hJ : UniqueDiffOn ℝ J)
    {X : ℕ → ℝ → Lp ℝ 2 ν} {v a w : ℝ → Lp ℝ 2 ν}
    (hX : Tower (g.laplacian ν b) J X)
    (hv : ∀ t ∈ J, HasDerivWithinAt (X 0) (v t) J t)
    (ha : ∀ t ∈ J, HasDerivWithinAt v (a t) J t)
    (heq : ∀ t ∈ J, a t + (2:ℝ) • w t + (1 + ⟪X 1 t,X 0 t⟫) • X 1 t = 0) :
    ∃ F V B W : ℝ × M → ℝ, g.PointwiseKirchhoff ν J (X 0) v a w F V B W := by
  have := hν.regular.1
  obtain ⟨L⟩ := laplacian_regularizer hν b
  have hA := laplacian_selfAdjoint hν b
  have hn := laplacian_nonnegative hν b
  let Y := timeDerivative J X
  let Z := timeDerivative J Y
  let D := dampingTower X Z
  have hY : Tower (g.laplacian ν b) J Y := hX.timeDerivative hA hn hJ
  have hZ : Tower (g.laplacian ν b) J Z := hY.timeDerivative hA hn hJ
  have hD : Tower (g.laplacian ν b) J D := hX.damping hZ
  refine ⟨L.trajectory X,L.trajectory Y,L.trajectory Z,L.trajectory D,
    L.trajectory_smooth hX,L.trajectory_smooth hY,L.trajectory_smooth hZ,L.trajectory_smooth hD,?_⟩
  intro t ht
  obtain ⟨hy,hz⟩ := first_second hJ hv ha ht
  change Y 0 t = v t at hy
  change Z 0 t = a t at hz
  have he : Z 0 t + (2:ℝ) • w t + stiffness X t • X 1 t = 0 := by
    rw [hz]
    exact heq t ht
  have hd : D 0 t = w t := dampingTower_zero he
  obtain ⟨hi,hs⟩ := laplacian_strain hν (hX.1 0 t ht)
    (L.trajectory_space hX ht) (L.trajectory_ae hX ht)
  refine ⟨L.trajectory_ae hX ht,?_,?_,?_,hi,
    fun p => ⟨L.trajectory_time hX ht p,L.trajectory_time hY ht p⟩,?_⟩
  · rw [← hy]
    exact L.trajectory_ae hY ht
  · rw [← hz]
    exact L.trajectory_ae hZ ht
  · rw [← hd]
    exact L.trajectory_ae hD ht
  intro i x hx
  have ha' : g.negLap i (fun z => L.trajectory X (t,z)) x =
      L.trajectory (fun j => X (j+1)) (t,(coords d i).symm x) :=
    L.expression_value i hA (extends_expression hν b i) (g.smooth i) (g.smooth_drift i)
      (u := fun j => X j t) (fun j => hX.1 j t ht) hx
  rw [← hd] at he
  rw [ha',← hs]
  exact L.trajectory_equation hX.shift hZ hD ht he ((coords d i).symm x)

end Cometric

end Kirchhoff.Weights.Domains.Chart
