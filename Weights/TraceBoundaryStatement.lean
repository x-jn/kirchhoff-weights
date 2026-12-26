module

public import Weights.ConeTrace
public import Weights.ConeSlope
public import Weights.BoundaryChartNormal

/-!
# The classical boundary conditions on a smooth domain

A normal is obtained by normalizing the gradient of any regular local
defining function positive on the domain side. All these choices are
quantified in the Neumann condition. Spatial derivatives are taken on
the closed domain, so the representative needs no smooth extension to
its exterior.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Filter Metric BoundaryChart
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {x ν : Space d}

/-- Unit inward normal defined in any local smooth chart. -/
def IsInwardUnitNormal (Ω : Set (Space d)) (x ν : Space d) : Prop :=
  x ∈ frontier Ω ∧ ∃ (W : Set (Space d)) (ρ : Space d → ℝ), IsOpen W ∧ x ∈ W ∧
    ContDiffOn ℝ ∞ ρ W ∧ _root_.gradient ρ x ≠ 0 ∧
    (∀ y ∈ W, y ∈ Ω ↔ 0 < ρ y) ∧ ν = inwardNormal ρ x

theorem IsInwardUnitNormal.norm (h : IsInwardUnitNormal Ω x ν) : ‖ν‖ = 1 := by
  obtain ⟨_,_,_,_,_,_,hn,_,rfl⟩ := h
  exact inwardNormal_norm hn

theorem SmoothBoundary.exists_unitNormal (hs : SmoothBoundary Ω) (hx : x ∈ frontier Ω) :
    ∃ ν, IsInwardUnitNormal Ω x ν := by
  obtain ⟨n,σ,g,hσ,hg,hv,hΩ⟩ := hs.graph hx
  obtain ⟨W,hW,ho,hw⟩ := _root_.mem_nhds_iff.mp hΩ
  exact ⟨_,hx,W,fun y => σ * (y n - g y),ho,hw,(height_smooth n σ hg).contDiffOn,
    height_gradient_ne_zero hg hv hσ x,fun _ hy => hW hy,rfl⟩

theorem SmoothBoundary.uniqueDiffOnClosure (hs : SmoothBoundary Ω) (ho : IsOpen Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  apply uniqueDiffOn_closure_of_cones ho
  intro y hy
  obtain ⟨n,σ,g,hσ,hg,hv,hΩ⟩ := hs.graph hy
  exact ⟨_,inter_subset_left,cone_of_defining (height_smooth n σ hg) hΩ
    (inward hg hv hσ y) zero_lt_one⟩

/-- The value or normal derivative at every boundary point. -/
def ClassicalBoundary (Ω : Set (Space d)) (b : Boundary) (f : Space d → ℝ) : Prop :=
  match b with
  | .dirichlet => ∀ x ∈ frontier Ω, f x = 0
  | .neumann => ∀ x ∈ frontier Ω, ∀ ν, IsInwardUnitNormal Ω x ν →
      fderivWithin ℝ f (closure Ω) x ν = 0

theorem fderivWithin_components (f : Space d → ℝ) (T : Set (Space d)) (x v : Space d) :
    fderivWithin ℝ f T x v = ∑ i, partialDWithin T i f x * v i := by
  calc
    _ = fderivWithin ℝ f T x (∑ i, v i • dir i) := by rw [Cone.sum_dir]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,partialDWithin,mul_comm]

end Kirchhoff.Weights.Domains
