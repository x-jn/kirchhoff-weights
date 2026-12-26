module

public import Weights.DomainChartTests
public import Weights.DomainPatch

/-!
# Smooth reference towers

A cutoff equal to one around the center has iterates in every domain
because the realization extends the differential expression on tests.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ρ : Measure M} {A : Lp ℝ 2 ρ →ₗ.[ℝ] Lp ℝ 2 ρ}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {e : OpenPartialHomeomorph M (Space d)}

theorem restrictData_embed (e : OpenPartialHomeomorph M (Space d)) (ρ : Measure M)
    (u : Lp ℝ 2 (chartMeasure e ρ)) : restrictData e ρ (embed e ρ u) = u := by
  apply ext_inner_right ℝ
  intro w
  rw [restrictData_inner, (embed e ρ).inner_map_map]

theorem restrictData_extend {u : Lp ℝ 2 ρ} {f : Space d → ℝ}
    (h : (u : M → ℝ) =ᵐ[ρ] extend e f) :
    (restrictData e ρ u : Space d → ℝ) =ᵐ[chartMeasure e ρ] f := by
  obtain ⟨w,hw,rfl⟩ := exists_embed_of_ae e ρ f u h
  rwa [restrictData_embed]

theorem weakTower_of_test (hA : IsSelfAdjoint A) (hL : ExtendsExpression A e G b)
    (hg : ContDiffOn ℝ ∞ G e.target) (hb : ContDiffOn ℝ ∞ b e.target) (φ : Test e.target) :
    ∃ u : ℕ → Lp ℝ 2 (chartMeasure e ρ),
      WeakTower (chartMeasure e ρ) e.target G b u ∧
      (u 0 : Space d → ℝ) =ᵐ[chartMeasure e ρ] φ.f ∧
      ∀ i, ∃ f : Space d → ℝ, ContDiff ℝ ∞ f ∧
        (u i : Space d → ℝ) =ᵐ[chartMeasure e ρ] f := by
  let T := testImage e.open_target hg hb
  let ψ : ℕ → Test e.target := fun i => T^[i] φ
  choose u z hu hz h using fun i => hL (ψ i)
  have hu' (i : ℕ) : (u i, u (i+1)) ∈ A.graph := by
    have he : z i = u (i+1) := by
      apply Lp.ext
      have hs : ψ (i+1) = T (ψ i) := iterate_succ_apply' T i φ
      have hh := hu (i+1)
      rw [hs] at hh
      exact (hz i).trans hh.symm
    rw [← he]
    exact h i
  exact ⟨_, weakTower_of_graph hA hL u hu', restrictData_extend (hu 0),
    fun i => ⟨_, (ψ i).smooth, restrictData_extend (hu i)⟩⟩

namespace Patch

variable {V : Set (Space d)} {a : Space d} {R : Radial G V a} (P : Patch R)

def referenceTest : Test V where
  f := P.cut
  smooth := P.cut.contDiff
  compact := by rw [HasCompactSupport, P.cut_support]; exact P.compact_K
  inside := by rw [P.cut_support]; exact P.K_subset

end Patch

end Kirchhoff.Weights.Domains.Chart
