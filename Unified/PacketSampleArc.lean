module

public import Unified.PacketSampleOffset
public import Unified.PacketSampleSource
public import Damping.SpectralTrialControl
public import Weights.ClusterReading

@[expose] public section

/-!
# Amplitudes and drift before the matching equations are solved
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
open Damping.Arcs (Control)

namespace PacketSystem.Trials

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ} {H B C : ℝ}
    (q : g.Trials f k L H B C) (x : X) {i : ℕ}
include q

theorem point_size (hi : i < c.N) (j : support M) :
    ‖g.point (f x) (k x) i j‖ ≤ 2*H := by
  have hh : ∀ j, ‖g.error (f x) (k x) i j‖ ≤ tolerance (r j) :=
    q.inside x i hi.le
  exact ((q.window x).profile _ hi).reading_bound hh
    ((q.section_energy x hi).trans_le ((q.window x).energy i hi)) j

theorem sampled_control (hi : i < c.N) :
    Control (Damping.Arcs.ceiling H) g.T (rigidity ν g.β (g.arc (f x) (k x) i)) :=
  ((q.window x).profile _ hi).control
    ((c.packetPath (f x) (k x)).trajectory_solves g.elastic g.damping g.time
      (c.marked g.start) g.θ i) (q.trial_energy x hi) (q.trial_load x hi)

theorem sampled_drift {F : ℝ} {A : Finset (support M)} {ε : support M → ℝ} {t : ℝ}
    (hi : i < c.N) (hσ : ∀ j, 0 ≤ (D j).2 * g.ρ i)
    (hC : 0 ≤ F) (hρ : 0 ≤ g.ρ i) (h₁ : g.ρ i ≤ 1) (hr : ∀ j, 1 ≤ r j)
    (hu : ∀ j, |(D j).1| ≤ F*r j)
    (hp : ∀ j ∉ A, ‖g.point (f x) (k x) i j‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) (hε : ∀ j, ε j ≤ 1)
    (hm : ∑ j, r j * ε j ≤ 1) (ht : t ∈ Icc 0 g.T) :
    |(reading ν A g.β (g.arc (f x) (k x) i t)).1 -
      (reading ν A g.β (g.arc (f x) (k x) i 0)).1| ≤
      driftPrice (Damping.Arcs.ceiling H) g.T F * g.ρ i := by
  let w := c.packetPath (f x) (k x)
  have hc : central (g.arc (f x) (k x) i 0) = g.point (f x) (k x) i :=
    w.central_initial g.elastic g.damping g.time (c.marked g.start) g.θ i
  refine (w.trajectory_solves g.elastic g.damping g.time (c.marked g.start) g.θ i).offset_drift
    (q.sampled_control x hi) (g.damping i) hσ hC hρ h₁ hr hu ?_ ?_ ?_ he hε hm ht
  · intro j
    change ‖central (g.arc (f x) (k x) i 0) j‖ ≤ _
    rw [hc]
    have ho := ((q.window x).profile _ hi).one
    exact (q.point_size x hi j).trans
      (le_trans (by nlinarith only [ho]) (Damping.Arcs.ceiling_upper ho))
  · intro j
    change ‖oscillation (g.arc (f x) (k x) i 0) j‖ ≤ _
    rw [arc,Candidate.trajectory_initial]
    exact (oscillation_bound _ _ j).trans
      (mul_le_mul_of_nonneg_left (q.inside x i hi.le j) zero_le_two)
  intro j hj
  change ‖central (g.arc (f x) (k x) i 0) j‖ ≤ _
  rw [hc]
  exact (hp j hj).trans (le_mul_of_one_le_left ((tolerance_pos _).le.trans (he j)) one_le_two)

end PacketSystem.Trials
end Kirchhoff.Unified.Stage.Restore.Clock
