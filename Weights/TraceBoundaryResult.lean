module

public import Weights.TraceBoundaryStatement
public import Weights.TraceBoundaryEnergy
public import Weights.TraceBoundaryNormal
public import Weights.ConeExtension

/-!
# Classical boundary values of the two variational Laplacians

Dirichlet data need only be continuous on the closure and belong to the
closed test graph. The Neumann result uses a smooth representative of
the value in the operator graph. Its image need only be square integrable.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Filter MeasureTheory BoundaryChart TraceBoundary
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}

/-- Continuity up to the boundary and membership in H¹₀ force the
pointwise Dirichlet condition. -/
theorem dirichlet_boundary_value (ho : IsOpen Ω) (hs : SmoothBoundary Ω)
    {u : EnergySpace Ω .dirichlet} (he : f =ᵐ[μ Ω] embedding Ω .dirichlet u)
    (hf : ContinuousOn f (closure Ω)) : ClassicalBoundary Ω .dirichlet f := by
  intro x hx
  obtain ⟨n,σ,z,hσ,hz,hv,hΩ⟩ := hs.graph hx
  have hh := (dirichlet_balanced u he n).flux_zero ho hs (aligned_continuous hf n) hx
    (height_smooth n σ hz) hΩ
  rw [aligned_flux,partialD_height hz hv] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by rcases hσ with rfl|rfl <;> simp)

/-- With a smooth representative on the closure, the variational
Neumann equation forces the pointwise normal derivative to vanish. -/
theorem neumann_boundary_value (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) {u w : H Ω} (h : (u,w) ∈ (laplacian Ω .neumann).graph)
    (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f (closure Ω)) :
    ClassicalBoundary Ω .neumann f := by
  intro x hx ν hν
  obtain ⟨_,W,ρ,hw,hxw,hρ,hn,hp,rfl⟩ := hν
  have hc (i : Fin d) : ContinuousOn (partialDWithin (closure Ω) i f) (closure Ω) :=
    (partialDWithin_smooth (hs.uniqueDiffOnClosure ho) hf i).continuousOn
  rw [fderivWithin_components,sum_normal_eq_zero_iff hn]
  exact (neumann_balanced ho hb h he hf).local_flux_zero ho hs hc hx hw hxw hρ hp

theorem boundary_value (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hs : SmoothBoundary Ω)
    {b : Boundary} {u g : H Ω} (h : (u,g) ∈ (laplacian Ω b).graph)
    (he : f =ᵐ[μ Ω] u) (hf : ContDiffOn ℝ ∞ f (closure Ω)) :
    ClassicalBoundary Ω b f := by
  cases b with
  | dirichlet =>
    obtain ⟨v,rfl,_⟩ := (laplacian_graph ho .dirichlet u g).mp h
    exact dirichlet_boundary_value ho hs he hf.continuousOn
  | neumann => exact neumann_boundary_value ho hb hs h he hf

/-- Boundary values for one spacetime representative, including any
one-sided time endpoint belonging to J. -/
theorem boundary_values (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hs : SmoothBoundary Ω)
    {J : Set ℝ} {b : Boundary} {u w : ℝ → H Ω} {G : ℝ × Space d → ℝ}
    (h : ∀ t ∈ J, (u t,w t) ∈ (laplacian Ω b).graph)
    (he : ∀ t ∈ J, (fun x => G (t,x)) =ᵐ[μ Ω] u t)
    (hf : ContDiffOn ℝ ∞ G (J ×ˢ closure Ω)) :
    ∀ t ∈ J, ClassicalBoundary Ω b (fun x => G (t,x)) := by
  intro t ht
  exact boundary_value ho hb hs (h t ht) (he t ht)
    (hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht,hx⟩))

/-- Joint smooth extension and classical boundary conditions from the
interior representative and the local L² estimates. -/
theorem extend_with_boundary_values (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : SmoothBoundary Ω) {J : Set ℝ} (hJ : Convex ℝ J) (hu : UniqueDiffOn ℝ J)
    {b : Boundary} {u w : ℝ → H Ω} {F : ℝ × Space d → ℝ}
    (h : ∀ t ∈ J, (u t,w t) ∈ (laplacian Ω b).graph)
    (he : ∀ t ∈ J, (fun x => F (t,x)) =ᵐ[μ Ω] u t)
    (hf : ContDiffOn ℝ ∞ F (J ×ˢ Ω))
    (hc : ∀ x₀ ∈ frontier Ω, ∃ U, IsOpen U ∧ U ⊆ Ω ∧ LocalCone x₀ Ω U ∧
      ∀ a, L2Plot U J (fun t => partialWord a (fun x => F (t,x)))) :
    ∃ G : ℝ × Space d → ℝ, ContDiffOn ℝ ∞ G (J ×ˢ closure Ω) ∧ EqOn G F (J ×ˢ Ω) ∧
      ∀ t ∈ J, (fun x => G (t,x)) =ᵐ[μ Ω] u t ∧ ClassicalBoundary Ω b (fun x => G (t,x)) := by
  obtain ⟨G,hG,ha⟩ := extend_of_cones ho hJ hu hf hc
  have hg : ∀ t ∈ J, (fun x => G (t,x)) =ᵐ[μ Ω] u t := by
    intro t ht
    filter_upwards [he t ht,ae_restrict_mem ho.measurableSet] with x hx hm
    exact (ha (show (t,x) ∈ J ×ˢ Ω from ⟨ht,hm⟩)).trans hx
  exact ⟨G,hG,ha,fun t ht => ⟨hg t ht,boundary_values ho hb hs h hg hG t ht⟩⟩

theorem ClassicalBoundary.dirichlet_limit (h : ClassicalBoundary Ω .dirichlet f)
    (hf : ContinuousOn f (closure Ω)) {x : Space d} (hx : x ∈ frontier Ω) :
    Tendsto f (𝓝[Ω] x) (𝓝 0) := by
  rw [← h x hx]
  exact (hf x hx.1).mono subset_closure

theorem ClassicalBoundary.neumann_limit (h : ClassicalBoundary Ω .neumann f)
    (ho : IsOpen Ω) (hs : SmoothBoundary Ω) (hf : ContDiffOn ℝ ∞ f (closure Ω))
    {x ν : Space d} (hx : x ∈ frontier Ω) (hν : IsInwardUnitNormal Ω x ν) :
    Tendsto (fun y => fderiv ℝ f y ν) (𝓝[Ω] x) (𝓝 0) := by
  have hc : ContinuousOn (fun y => fderivWithin ℝ f (closure Ω) y ν) (closure Ω) :=
    (hf.fderivWithin (m := ∞) (hs.uniqueDiffOnClosure ho) (by simp)).continuousOn.clm_apply
      continuousOn_const
  rw [← h x hx ν hν]
  apply ((hc x hx.1).mono subset_closure).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hy) subset_closure)]

end Kirchhoff.Weights.Domains
