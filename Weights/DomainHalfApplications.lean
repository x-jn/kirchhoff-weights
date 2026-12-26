module

public import Weights.DomainHalf
public import Weights.DomainLaplacian
public import Weights.DomainManifoldLaplacian

@[expose] public section

/-!
# Euclidean and Riemannian form domains in spectral coordinates
-/

noncomputable section

namespace Kirchhoff.Weights.Domains

open Set Filter MeasureTheory Function Topology
open scoped RealInnerProductSpace ContDiff Manifold

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {γ φ : ℝ → ℝ} {ε T : ℝ}

theorem laplacian_half_domain (ho : IsOpen Ω) (b : Boundary) (x : H Ω) :
    (∃ y : H Ω, HasSpectralPower (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      (1/2) x y) ↔ x ∈ Set.range (embedding Ω b) :=
  @ClosedForm.half_domain (H Ω) (EnergySpace Ω b)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (embedding Ω b)
    (embedding_injective ho b) (embedding_dense ho b)
    (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b) x

theorem laplacian_half_norm (ho : IsOpen Ω) (u : EnergySpace Ω b) :
    ∃ y : H Ω, HasSpectralPower (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      (1/2) (embedding Ω b u) y ∧ ‖y‖ ^ 2 = ‖gradient Ω b u‖ ^ 2 := by
  obtain ⟨y,hy,he⟩ := @ClosedForm.has_half (H Ω) (EnergySpace Ω b)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (embedding Ω b)
    (embedding_injective ho b) (embedding_dense ho b)
    (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b) u
  have h := energy_inner u u
  simp only [real_inner_self_eq_norm_sq] at h
  exact ⟨y,hy,add_left_cancel (he.symm.trans h)⟩

theorem laplacian_no_form_trace {P Q D : ℝ → H Ω} {ho : IsOpen Ω}
    (h : IntrinsicOutcome (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
      γ φ ε T P Q D) :
    ∃ u : ℝ → EnergySpace Ω b, ContDiffOn ℝ ∞ u (Ico 0 T) ∧
      EqOn (embedding Ω b ∘ u) P (Ico 0 T) ∧
      ∀ x v, ¬ Tendsto (fun t => (u t,Q t)) (𝓝[<] T) (𝓝 (x,v)) :=
  @ClosedForm.no_form_trace (H Ω) (EnergySpace Ω b)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (embedding Ω b) (laplacian_selfAdjoint ho b) (laplacian_nonnegative ho b)
    (embedding_injective ho b) (embedding_dense ho b) γ φ ε T P Q D h

namespace Chart.Cometric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space d) M]
  {g : Cometric d M} [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [IsFiniteMeasureOnCompacts ν]

theorem laplacian_half_domain (hν : g.IsVolume ν) (b : Boundary) (x : Lp ℝ 2 ν) :
    (∃ y : Lp ℝ 2 ν, HasSpectralPower (laplacian_selfAdjoint hν b)
      (laplacian_nonnegative hν b) (1/2) x y) ↔ x ∈ Set.range (g.inclusion ν b) :=
  ClosedForm.half_domain (g.inclusion_injective ν b) (inclusion_dense hν b)
    (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b) x

theorem laplacian_half_norm (hν : g.IsVolume ν) (u : g.Energy ν b) :
    ∃ y : Lp ℝ 2 ν, HasSpectralPower (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b)
      (1/2) (g.inclusion ν b u) y ∧ ‖y‖ ^ 2 = ‖g.gradient ν b u‖ ^ 2 := by
  obtain ⟨y,hy,he⟩ := ClosedForm.has_half (g.inclusion_injective ν b) (inclusion_dense hν b)
    (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b) u
  have h := energy_inner u u
  simp only [real_inner_self_eq_norm_sq] at h
  exact ⟨y,hy,add_left_cancel (he.symm.trans h)⟩

theorem laplacian_no_form_trace {P Q D : ℝ → Lp ℝ 2 ν} {hν : g.IsVolume ν}
    (h : IntrinsicOutcome (laplacian_selfAdjoint hν b) (laplacian_nonnegative hν b)
      γ φ ε T P Q D) :
    ∃ u : ℝ → g.Energy ν b, ContDiffOn ℝ ∞ u (Ico 0 T) ∧
      EqOn (g.inclusion ν b ∘ u) P (Ico 0 T) ∧
      ∀ x v, ¬ Tendsto (fun t => (u t,Q t)) (𝓝[<] T) (𝓝 (x,v)) :=
  ClosedForm.no_form_trace (g.inclusion_injective ν b) (inclusion_dense hν b) h

end Chart.Cometric

end Kirchhoff.Weights.Domains
