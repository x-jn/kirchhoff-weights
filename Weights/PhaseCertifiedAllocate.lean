module

public import Weights.PhaseCertifiedSteps
public import Unified.TrialAllocate

@[expose] public section

/-!
# A single local premise

Both the scalar and eigenfrequency arguments now require just the
one-stage correction on a marked history. All scale, period, width
and coefficient choices are made by the preceding estimates.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Filter

variable {γ φ : ℝ → ℝ}

theorem finite_of_correction
    (h : ∀ {s : Certified γ φ} {c : ClockBounds s} {b : BandBounds c}
      {μ : ℝ} {K p : ℕ} [NeZero p] {z : Param p} {u : Plan b μ K z} {R : ℝ},
      u.AtScale R → ∀ ω : Label → ℝ,
        (∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) → u.Correct R ω) :
    Atomic.FiniteSteps γ φ := by
  apply finite_of_plans
  intro s c b μ K p hp z hz
  obtain ⟨u,hu⟩ := hz.allocate
  exact ⟨u,hu.mono fun _ hR => ⟨hR,h hR⟩⟩

end Damping.Clusters.Certified
