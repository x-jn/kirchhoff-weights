module

public import Weights.ClusterMotion
public import Damping.TransferArc

@[expose] public section

/-!
# The true coefficient along every packet trial

Control is established before matching the trial endpoints. The energy
of the low-velocity restoration is bounded using the whole input tube.
No candidate agreement is used in this estimate.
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

def phaseTime (i : ℕ) :=
  (c.packetPath z κ).duration g.elastic g.damping g.time (c.marked g.start) g.θ i

def phaseField (i : ℕ) :=
  (c.packetPath z κ).extended g.elastic g.damping g.time (c.marked g.start) g.θ i

def phasePeriod (i : ℕ) := Period.ofPhysical (g.phaseField z κ i) (g.phaseTime z κ i)

theorem phaseTime_mem (i : ℕ) : g.phaseTime z κ i ∈ Icc 0 g.T :=
  (c.packetPath z κ).duration_mem g.elastic g.damping g.time (c.marked g.start) g.θ i

theorem phaseField_continuous (i : ℕ) : Continuous (g.phaseField z κ i) :=
  (c.packetPath z κ).extended_continuous g.elastic g.damping g.time (c.marked g.start) g.θ i

namespace Trials

variable {g} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
  {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ} {H B C F : ℝ}
  (q : g.Trials f k L H B C) (x : X) {i : ℕ}


include q in
theorem trial_energy (hi : i < c.N) :
    Weights.Cluster.energy ν g.β 0 ((c.packetPath (f x) (k x)).trajectory g.elastic g.damping g.time (c.marked g.start) g.θ i 0) ≤ H := by
  have h := g.levels (q.window x) q.sign (q.reserve x)
  rw [Candidate.trajectory_initial,energy_assemble]
  exact restored_energy_le _ _ _ (h.sign i hi) (h.value_le i hi)
    (h.base i hi _ (q.inside x i hi.le))

include q in
theorem trial_load (hi : i < c.N) :
    boost H g.T * load ν g.β (excess (L i)) ((c.packetPath (f x) (k x)).trajectory g.elastic g.damping g.time (c.marked g.start) g.θ i 0) ≤ 1 := by
  have he := q.trial_energy x hi
  rw [Candidate.trajectory_initial,energy_assemble] at he
  rw [Candidate.trajectory_initial]
  have hw := q.window x
  refine (hw.profile i hi).initial_load he (q.inside x i hi.le) (hw.unit i hi) ?_
  rw [Candidate.state,restored,initialBudget_replaceV _ (hw.active i hi)]
  exact hw.small i hi

include q in
theorem phaseControl (hi : i < c.N) :
    Control (Damping.Arcs.ceiling H) g.T (g.phaseField (f x) (k x) i) := by
  have h := (q.window x).profile i hi
  have hc := h.control ((c.packetPath (f x) (k x)).trajectory_solves g.elastic g.damping g.time (c.marked g.start) g.θ i)
    (q.trial_energy x hi) (q.trial_load x hi)
  exact hc.congr fun _ ht => extend_eq _ ht

include q in
theorem phaseValid (hi : i < c.N) (hF : Damping.Arcs.ceiling H ≤ F)
    (hd : Admissible F (g.phaseTime (f x) (k x) i)) :
    Period.Valid F (g.phasePeriod (f x) (k x) i) := by
  have hc := (q.phaseControl x hi).enlarge hF
  refine Period.Valid.of_physical (g.phaseField_continuous _ _ i) hd hc.one ?_
  intro t ht
  have ht' := Icc_subset_Icc_right (g.phaseTime_mem (f x) (k x) i).2 ht
  exact ⟨by rw [← one_div,div_le_iff₀' hc.pos]; exact hc.lower _ ht',hc.upper _ ht'⟩

end Trials
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
