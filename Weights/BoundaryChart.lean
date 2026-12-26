module

public import Weights.BoundaryRegularChart
public import Weights.BoundaryChartGraph
public import Weights.BoundaryChartInverse

/-!
# Local graph translations preserving the domain

The global change of variables is the identity off a closed ball on which
the boundary is a graph. Its horizontal displacement is a cutoff times
the parameter, and its vertical displacement keeps the signed height
above that graph fixed. Injectivity keeps the closed ball invariant.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Metric Function Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {x₀ : Space d}

open BoundaryChart

/-- The graph condition alone supplies the required family near each
boundary point, with no boundedness assumption away from that point. -/
theorem SmoothBoundary.chartAt (hs : SmoothBoundary Ω) (ho : IsOpen Ω)
    (x₀ : Space d) (hx : x₀ ∈ frontier Ω) : Nonempty (GraphChart Ω x₀) := by
  obtain ⟨n,σ,g,hσ,hg,hv,hΩ⟩ := hs.graph hx
  obtain ⟨R,hR,hK⟩ := nhds_basis_closedBall.mem_iff.mp hΩ
  have hgK (x : Space d) (hx : x ∈ closedBall x₀ R) : x ∈ Ω ↔ 0 < σ * (x n - g x) :=
    hK hx
  let χ : ContDiffBump x₀ := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hχ (x : Space d) (hx : x ∉ closedBall x₀ R) : χ x = 0 :=
    χ.zero_of_le_dist (le_of_not_gt (fun h => hx (mem_closedBall.mpr h.le)))
  have hΦ := shift_smooth n hg (show ContDiff ℝ ∞ (⇑χ) from χ.contDiff)
  obtain ⟨r,hr,Ψ,hΨ,hleft,hright⟩ := inverse_ball hΦ (shift_zero _ _ _)
    (isCompact_closedBall x₀ R) (fun p x hx => shift_fixed n g p x (hχ x hx))
  have hkeep (p : Space d) (hp : p ∈ ball (0 : Space d) r) (x : Space d) :
      shift n g χ p x ∈ Ω ↔ x ∈ Ω :=
    BoundaryChart.maps_iff hv hgK hχ (hleft p hp).injective x
  have hf : ContDiff ℝ ∞ (fun x : Space d => σ * (x n - g x)) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) n).contDiff.sub hg)
  refine ⟨{
    U := Ω ∩ ball x₀ (R/2)
    P := ball 0 r
    n := n
    Φ := shift n g χ
    Ψ := Ψ
    b := coeff n g
    openU := ho.inter isOpen_ball
    subset := inter_subset_left
    cone := cone_of_defining hf hΩ (inward hg hv hσ x₀) (half_pos hR)
    openP := isOpen_ball
    zero := mem_ball_self hr
    convex := convex_ball _ _
    smooth := hΦ.contDiffOn
    smoothInv := hΨ
    left := hleft
    right := hright
    maps := fun p hp x hx => (hkeep p hp x).mpr hx
    mapsInv := ?_
    origin := shift_zero _ _ _
    smoothCoeff := fun i => (coeff_smooth hg n i).contDiffOn
    normal := fun p _ x => coeff_normal hg hv p x
    tangent := fun i p _ x hx => BoundaryChart.tangent hg n i p x
      (χ.one_of_mem_closedBall (ball_subset_closedBall hx.2))
  }⟩
  intro p hp x hx
  apply (hkeep p hp (Ψ p x)).mp
  rw [hright p hp x]
  exact hx

/-- Interface for the bounded-domain regularity theorem. -/
theorem SmoothBoundary.chart (hs : SmoothBoundary Ω) (ho : IsOpen Ω)
    (_hb : Bornology.IsBounded Ω) (x₀ : Space d) (hx : x₀ ∈ frontier Ω) :
    Nonempty (GraphChart Ω x₀) :=
  hs.chartAt ho x₀ hx

end Kirchhoff.Weights.Domains
