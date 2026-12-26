module

public import Weights.DomainLaplaceBeltrami
public import Weights.DomainManifoldStrong
public import Weights.DomainHalfApplications

@[expose] public section

/-!
# Application to a smooth Riemannian tangent bundle

There is one canonical volume. The two choices of boundary form
remain available on incomplete manifolds. The supplementary identities
below hold for the same fields as the outcome, without reselection of
a solution or a time interval.
-/

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Riemannian

open MeasureTheory Filter Function Set Topology Damping Bundle
open scoped ContDiff Manifold RealInnerProductSpace

variable {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Space d) M]
  [IsManifold 𝓘(ℝ, Space d) ∞ M]
  [r : RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Space d) ∞ (Space d)
    (fun p : M => TangentSpace 𝓘(ℝ, Space d) p)]
  [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {γ φ : ℝ → ℝ} {δ σ ε T : ℝ} {b : Boundary}

theorem operator_example (hγ : RegularDamping γ)
    (h : Spectral.OperatorExample (selfAdjoint d M b)
      (Spectral.nonnegative_iff.mpr (nonnegative d M b)) γ φ ε) :
    Cometric.ManifoldOutcome (cometric d M).isVolume_riemannianVolume b γ φ ε :=
  Cometric.manifold_operator_example (cometric d M).isVolume_riemannianVolume hγ h

theorem power_example (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hlt : σ < 1/4)
    (h : Spectral.OperatorExample (selfAdjoint d M b)
      (Spectral.nonnegative_iff.mpr (nonnegative d M b))
      (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) ε) :
    Cometric.ManifoldGevreyOutcome (cometric d M).isVolume_riemannianVolume b
      (Powers.power δ σ) (LogWeights.weight (effectiveExponent δ σ)) ε
      (if δ = 0 then 1 else 1 / (1 - 2 * σ)) :=
  Cometric.manifold_power_example (cometric d M).isVolume_riemannianVolume hδ hσ hlt h

variable {P Q Z D : ℝ → Lp ℝ 2 (canonicalVolume d M)} {F V B W : ℝ × M → ℝ}

/-- The graph equation, absence of a strong limit in the selected
Sobolev space, and the equation using the actual tangent gradient. -/
theorem physical
    (hi : IntrinsicOutcome (selfAdjoint d M b) (nonnegative d M b) γ φ ε T P Q D)
    (h : (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W) :
    (∃ Y : ℝ → Lp ℝ 2 (canonicalVolume d M), ContDiffOn ℝ ∞ Y (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, (P t,Y t) ∈ (operator d M b).graph ∧
      (cometric d M).positiveLap (fun z => F (t,z)) =ᵐ[canonicalVolume d M] Y t ∧
      Z t + (2:ℝ) • D t + (1 + ⟪Y t,P t⟫) • Y t = 0) ∧
    (∃ u : ℝ → (cometric d M).Energy (canonicalVolume d M) b, ContDiffOn ℝ ∞ u (Ico 0 T) ∧
      EqOn ((cometric d M).inclusion (canonicalVolume d M) b ∘ u) P (Ico 0 T) ∧
      ∀ x v, ¬ Tendsto (fun t => (u t,Q t)) (𝓝[<] T) (𝓝 (x,v))) ∧
    ∀ t ∈ Ico 0 T,
    Integrable (fun y => ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖^2)
      (canonicalVolume d M) ∧
    ∀ p : M, B (t,p) + 2 * W (t,p) +
      (1 + ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖ ^ 2 ∂canonicalVolume d M) *
        (cometric d M).positiveLap (fun z => F (t,z)) p = 0 := by
  have hν := (cometric d M).isVolume_riemannianVolume
  exact ⟨h.strong (b := b) hν hi.2.2.2.2.1,
    Cometric.laplacian_no_form_trace (hν := hν) (b := b) hi, fun _ ht => pointwise h ht⟩

/-- The zero symbol gives precisely the undamped equation pointwise. -/
theorem physical_undamped
    (hi : IntrinsicOutcome (selfAdjoint d M b) (nonnegative d M b) (fun _ => 0) φ ε T P Q D)
    (h : (cometric d M).PointwiseKirchhoff (canonicalVolume d M) (Ico 0 T) P Q Z D F V B W)
    {t : ℝ} (ht : t ∈ Ico 0 T) (p : M) :
    W (t,p) = 0 ∧ B (t,p) +
      (1 + ∫ y, ‖riemannianGradient (d := d) (fun z => F (t,z)) y‖ ^ 2 ∂canonicalVolume d M) *
        (cometric d M).positiveLap (fun z => F (t,z)) p = 0 := by
  have hz := (h.undamped (cometric d M).isVolume_riemannianVolume hi.zero_damping ht p).1
  have he := (pointwise h ht).2 p
  rw [hz,mul_zero,add_zero] at he
  exact ⟨hz,he⟩

end Kirchhoff.Weights.Domains.Chart.Riemannian
