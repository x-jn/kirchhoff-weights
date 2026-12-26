module

public import Weights.DomainManifold

/-!
# The coordinate divergence formula for the positive Laplace-Beltrami operator
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Function Topology
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {U : Set (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {ρ : Space d → ℝ}

private theorem flux_sum (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (φ : Test U) (j : Fin d) :
    (fun y => ρ y * G y (_root_.gradient φ.f y) j) =
      ∑ i, (columnFlux ho hg hρ i j (φ.der i)).f := by
  ext y
  change ρ y * (EuclideanSpace.proj j) (G y (_root_.gradient φ.f y)) = _
  rw [gradient_repr,map_sum,map_sum,Finset.mul_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul]
  exact mul_left_comm _ _ _

private theorem flux_div_test (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hp : ∀ y ∈ U, 0 < ρ y)
    (φ : Test U) (x : Space d) :
    ρ x * (∑ i, divergenceTest G ρ i (partialD i φ.f) x) =
      ∑ j, partialD j (fun y => ρ y * G y (_root_.gradient φ.f y) j) x := by
  have hs : ρ x * (∑ i, divergenceTest G ρ i (partialD i φ.f) x) =
      ∑ i, ∑ j, partialD j (columnFlux ho hg hρ i j (φ.der i)).f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => density_divergenceTest ho hg hρ hp i (φ.der i) x
  rw [hs,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd (i : Fin d) (_ : i ∈ Finset.univ) :
      DifferentiableAt ℝ (columnFlux ho hg hρ i j (φ.der i)).f x :=
    (columnFlux ho hg hρ i j (φ.der i)).smooth.differentiable (by simp) x
  rw [flux_sum ho hg hρ φ j,partialD,fderiv_sum hd]
  exact (map_sum (ContinuousLinearMap.apply ℝ ℝ (dir j))
    (fun i => fderiv ℝ (columnFlux ho hg hρ i j (φ.der i)).f x) Finset.univ).symm

/-- The classical Laplace-Beltrami formula, with the nonnegative sign
convention used by the spectral theorem. -/
theorem expression_eq_flux (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hp : ∀ y ∈ U, 0 < ρ y)
    {F : Space d → ℝ} (hF : ContDiffOn ℝ ∞ F U) {x : Space d} (hx : x ∈ U)
    (hs : ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫) :
    expression G (driftField G ρ) F x =
      -(∑ j, partialD j (fun y => ρ y * G y (_root_.gradient F y) j) x) / ρ x := by
  obtain ⟨φ,hφ⟩ := exists_local_test ho hF hx
  have grad_eq : _root_.gradient φ.f =ᶠ[𝓝 x] _root_.gradient F := by
    filter_upwards [hφ.fderiv (𝕜 := ℝ)] with y hy
    unfold _root_.gradient
    rw [hy]
  have he : (∑ j, partialD j (fun y => ρ y * G y (_root_.gradient F y) j) x) =
      ∑ j, partialD j (fun y => ρ y * G y (_root_.gradient φ.f y) j) x := by
    refine Finset.sum_congr rfl fun j _ => (partialD_congr ?_ j).eq_of_nhds
    filter_upwards [grad_eq] with y hy
    rw [hy]
  rw [he, ← flux_div_test ho hg hρ hp φ x, ← expression_congr hφ, expression_eq_divergence ρ hs]
  exact (eq_div_iff (hp x hx).ne').mpr (by ring)

namespace Cometric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]

theorem positiveLap_eq_flux (g : Cometric d M) {F : M → ℝ}
    (hF : ContMDiff 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) ∞ F) (i p : M) (hp : p ∈ (coords d i).source) :
    g.positiveLap F p =
      -(∑ j, partialD j (fun y => g.ρ i y * g.G i y (_root_.gradient (inCoords d i F) y) j)
        (coords d i p)) / g.ρ i (coords d i p) := by
  rw [positiveLap_chart g.isVolume_riemannianVolume hF i p hp]
  exact expression_eq_flux (coords d i).open_target (g.smooth i) (g.smooth_density i)
    (g.pos_density i) (smooth_inCoords hF i) ((coords d i).map_source hp)
    (g.symm i _ ((coords d i).map_source hp))

end Cometric

end Kirchhoff.Weights.Domains.Chart
