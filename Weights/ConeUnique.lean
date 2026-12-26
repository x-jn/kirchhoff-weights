module

public import Weights.ConeGeometry
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Uniqueness of derivatives at an apex

Taking a limit of nearby apices puts every inward velocity in the
tangent cone of the closed set. The velocities contain an open ball.
Consequently all the relative Fréchet derivatives on the spatial closure
are uniquely determined.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains

open Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω U : Set (Space d)} {x : Space d}

theorem LocalCone.unique (h : LocalCone x Ω U) (hu : U ⊆ Ω) (hx : x ∈ closure Ω) :
    UniqueDiffWithinAt ℝ (closure Ω) x := by
  obtain ⟨v,ε,hε,h⟩ := h
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hsub : ball v ε ⊆ tangentConeAt ℝ (closure Ω) x := by
    intro w hw
    refine mem_tangentConeAt_of_add_smul_mem
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0:ℝ))) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have htend : Tendsto (fun y => y + t • w) (𝓝[Ω] x) (𝓝 (x + t • w)) :=
      (continuous_id.add continuous_const).continuousWithinAt
    apply mem_closure_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε)]
      with y hy hy'
    exact hu (h y ⟨hy,hy'⟩ w hw t ht)
  have hs : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨v,interior_mono (hsub.trans Submodule.subset_span) ?_⟩
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self hε
  rw [uniqueDiffWithinAt_iff,hs]
  simp [hx]

theorem uniqueDiffOn_closure_of_cones (ho : IsOpen Ω)
    (hc : ∀ x ∈ frontier Ω, ∃ U, U ⊆ Ω ∧ LocalCone x Ω U) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hi : x ∈ Ω
  · exact (ho.uniqueDiffWithinAt hi).mono subset_closure
  · obtain ⟨U,hu,h⟩ := hc x (by rw [ho.frontier_eq]; exact ⟨hx,hi⟩)
    exact h.unique hu hx

end Kirchhoff.Weights.Domains
