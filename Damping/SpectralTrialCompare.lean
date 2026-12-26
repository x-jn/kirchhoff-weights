module

public import Damping.SpectralTrialControl
public import Weights.PhaseDamped
public import Unified.StageLossOverlap

@[expose] public section

/-!
# Comparing a trial period to an old or a new reference

Only the overlap of the two physical time intervals is used for
the stiffness discrepancy. Their durations can differ.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster Damping.Arcs
open Weights.Old (Period)
open Gevrey.Averaging (Admissible)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

/-- A comparison against the actual physical clock and field. -/
structure TracksPeriod (i : ℕ) (F δ : ℝ) (P : Period) : Prop where
  valid : Period.Valid F P
  compare : ∃ T : ℝ, ∃ h : ℝ → ℝ,
    P = Period.ofPhysical h T ∧ Control F T h ∧ |T - g.phaseTime z κ i| ≤ δ ∧
      ∀ t ∈ Icc 0 (min T (g.phaseTime z κ i)), |h t - g.phaseField z κ i t| ≤ δ

namespace Trials
variable {g} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
  {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ} {H B C F δ : ℝ}
  (q : g.Trials f k L H B C) (x : X) {i : ℕ}

include q in
theorem phaseClose (hi : i < c.N) (hF : Damping.Arcs.ceiling H ≤ F) {P : Period}
    (h : g.TracksPeriod (f x) (k x) i F δ P) :
    Period.Close P (g.phasePeriod (f x) (k x) i) ((1+F)*δ) := by
  obtain ⟨T,u,rfl,hc,hd,he⟩ := h.compare
  have ht := g.phaseTime_mem (f x) (k x) i
  have ha := (q.phaseControl x hi).enlarge hF
  exact Period.Close.of_physical hc.time ht.1 hc.pos.le
    (fun _ hu _ hv => hc.increment hu hv)
    (fun _ hu _ hv => ha.increment (Icc_subset_Icc_right ht.2 hu)
      (Icc_subset_Icc_right ht.2 hv)) hd he

end Trials

variable {g} {σ₀ : Type} {p₀ M₀ : ℕ} [NeZero p₀] {c₀ : Clock σ₀ p₀ M₀}
    {D₀ : support M₀ → Param} {r₀ : support M₀ → ℝ}
    {ν₀ : ∀ j, Measure (Band (D₀ j) (r₀ j))} [∀ j, IsProbabilityMeasure (ν₀ j)]
    {g₀ : c₀.PacketSystem D₀ r₀ ν₀}
    {X₀ : Type*} [TopologicalSpace X₀] {f₀ : X₀ → c₀.Path}
    {k₀ : X₀ → ℕ → Packets D₀ r₀ → ℝ} {L₀ : ℕ → support M₀ → ℝ} {H B C F δ : ℝ}
    {i : ℕ}

theorem Trials.tracksPrevious (q : g₀.Trials f₀ k₀ L₀ H B C) (x : X₀)
    (hi : i < c₀.N) (hF : Damping.Arcs.ceiling H ≤ F)
    (hD : Admissible F (g₀.phaseTime (f₀ x) (k₀ x) i))
    (hd : |g₀.phaseTime (f₀ x) (k₀ x) i - g.phaseTime z κ i| ≤ δ)
    (he : ∀ t ∈ Icc 0 (min (g₀.phaseTime (f₀ x) (k₀ x) i) (g.phaseTime z κ i)),
      |g₀.phaseField (f₀ x) (k₀ x) i t - g.phaseField z κ i t| ≤ δ) :
    g.TracksPeriod z κ i F δ (g₀.phasePeriod (f₀ x) (k₀ x) i) := by
  refine ⟨q.phaseValid x hi hF hD,_,_,rfl,?_,hd,he⟩
  have ha := (q.phaseControl x hi).enlarge hF
  exact Loss.shorten ha (g₀.phaseTime_mem _ _ i)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
