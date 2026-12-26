module

public import Unified.TrialFirst
public import Unified.TrialSubsequent
public import Weights.PhaseCertifiedAllocate

@[expose] public section

/-! # Finite corrections for the certified four-link chain -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Plan.AtScale.correct (h : u.AtScale R) (ω : Label → ℝ)
    (hw : ∀ i, |ω i - R * Ω s.a 1 (18/5) (factors z) i| ≤ 1) :
    u.Correct R ω := by
  intro M x hx _ _ hm
  cases M with
  | zero => exact h.first_correct hw x hm
  | succ m => exact h.subsequent_correct hw x hx hm

theorem finite_steps (γ φ : ℝ → ℝ) : Atomic.FiniteSteps γ φ := by
  apply finite_of_correction
  intro s c b μ K p hp z u R h
  exact h.correct

end Damping.Clusters.Certified
