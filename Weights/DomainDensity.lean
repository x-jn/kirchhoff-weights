module

public import Weights.DomainMetricPair
public import Weights.ChartMeasure
import Mathlib.Tactic.Choose

/-!
# Frequency coverage on a manifold from a single interior chart

Only the action on smooth compactly supported tests is used. No
completeness, discrete spectral resolution, or compact embedding of the
form domain is needed.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart

open MeasureTheory Filter Set Real
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {V : Set (Space d)} {μ : Measure (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}

theorem local_density {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →ₗ.[ℝ] E} (hA : IsSelfAdjoint A)
    (hd : 0 < d) (ho : IsOpen V) (hne : V.Nonempty)
    (hg : ContDiffOn ℝ ∞ G V)
    (hs : ∀ x ∈ V, ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫)
    (hp : ∀ x ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G x u,u⟫)
    (hμ : ∀ W : Set (Space d), IsOpen W → W.Nonempty → W ⊆ V → 0 < μ W)
    (J : Lp ℝ 2 μ →ₗᵢ[ℝ] E)
    (htest : ∀ φ : Test V, ∃ u z : Lp ℝ 2 μ,
      (u : Space d → ℝ) =ᵐ[μ] φ.f ∧ (z : Space d → ℝ) =ᵐ[μ] expression G b φ.f ∧
      (J u, J z) ∈ A.graph) : RelativelyDense (frequencySpectrum A) := by
  choose U L hu hl hgraph using htest
  obtain ⟨f, ψ, hf, hc, hi, hx, hψ, _, _, he⟩ := exists_eikonal_tests hd G ho hne hg hs hp
  let χ : Test V := ⟨f, hf, hc, hi⟩
  have hχ := test_pos ho hμ hu χ hx

  let K := ‖defect U L (wave χ ψ hψ 1 0) 1‖ ^ 2 +
    ‖defect U L (wave χ ψ hψ 1 (π/2)) 1‖ ^ 2
  have hk : 0 ≤ K := by unfold K; positivity
  have hC : 0 < (K + 1) / ‖U χ‖ ^ 2 := div_pos (by linarith) hχ
  apply relativelyDense_of_test_pair hA (Real.sqrt_pos.mpr hC)
  intro r hr
  refine ⟨_, _, _, _, hgraph (wave χ ψ hψ r 0), hgraph (wave χ ψ hψ r (π/2)), ?_, ?_⟩
  · rwa [J.norm_map, J.norm_map, mass hu]
  · rw [← J.map_smul, ← J.map_smul, ← J.map_sub, ← J.map_sub]
    simp only [J.norm_map]
    rw [mass hu, mul_pow, Real.sq_sqrt hC.le, mul_right_comm, div_mul_cancel₀ _ hχ.ne']
    refine (defect_bound hu hl χ hψ he hr).trans ?_
    change r ^ 2 * K ≤ (K + 1) * r ^ 2
    nlinarith [sq_nonneg r]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} {A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν}

/-- The local differential action of the operator in a chart, including
the requirement that all compactly supported smooth tests are in its domain. -/
def ExtendsExpression (A : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν)
    (e : OpenPartialHomeomorph M (Space d))
    (G : Space d → Space d →L[ℝ] Space d) (b : Space d → Space d) : Prop :=
  ∀ φ : Test e.target, ∃ u z : Lp ℝ 2 ν,
    (u : M → ℝ) =ᵐ[ν] extend e φ.f ∧
    (z : M → ℝ) =ᵐ[ν] extend e (expression G b φ.f) ∧ (u,z) ∈ A.graph

/-- Positive-dimensional smooth local cometric implies spectral relative
density for a self-adjoint realization on the entire manifold. -/
theorem manifold_relativelyDense [ν.IsOpenPosMeasure] (hA : IsSelfAdjoint A) (hd : 0 < d)
    (e : OpenPartialHomeomorph M (Space d)) (hne : e.source.Nonempty)
    (hg : ContDiffOn ℝ ∞ G e.target)
    (hs : ∀ x ∈ e.target, ∀ u v, ⟪G x u,v⟫ = ⟪u,G x v⟫)
    (hp : ∀ x ∈ e.target, ∀ u, u ≠ 0 → 0 < ⟪G x u,u⟫)
    (hL : ExtendsExpression A e G b) :
    RelativelyDense (frequencySpectrum A) := by
  obtain ⟨x,hx⟩ := hne
  refine local_density (b := b) hA hd e.open_target ⟨e x, e.map_source hx⟩ hg hs hp
    (chartMeasure_pos e ν) (embed e ν) ?_
  intro φ
  obtain ⟨u,z,hu,hz,huz⟩ := hL φ
  obtain ⟨v,hv,rfl⟩ := exists_embed_of_ae e ν φ.f u hu
  obtain ⟨w,hw,rfl⟩ := exists_embed_of_ae e ν (expression G b φ.f) z hz
  exact ⟨v,w,hv,hw,huz⟩

end Kirchhoff.Weights.Domains.Chart
