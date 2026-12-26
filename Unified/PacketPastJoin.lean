module

public import Damping.SpectralTrialControl

@[expose] public section

/-!
# Matching of the old packet coefficient

Agreement of the old solved path identifies the full packet at
the stop. The resulting endpoint identity includes every packet
correction and is independent of the clock of the next generation.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Transfer

variable {σ : Type} {p N : ℕ} [NeZero p] {c : Clock σ p N}
    {D : support N → Param} {r : support N → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support N → ℝ}
    {H B C M : ℝ} {i : ℕ}

theorem period_join (z : c.Path) (κ : ℕ → Packets D r → ℝ)
    (h : (c.packetPath z κ).Agreement g.elastic g.damping g.time (c.marked g.start) g.θ c.N)
    (hi : i < c.N) :
    (g.phasePeriod z κ i).curve 1 = (g.phasePeriod z κ (i+1)).curve 0 := by
  have h₀ := g.phaseTime_mem z κ i
  have h₁ := Set.left_mem_Icc.mpr g.time
  simp only [phasePeriod,Weights.Old.Period.ofPhysical,mul_one,mul_zero]
  unfold phaseField Candidate.extended
  rw [Damping.Arcs.extend_eq _ h₀,Damping.Arcs.extend_eq _ h₁]
  exact congrArg (Weights.Cluster.coefficient ν g.β) (h.joins _ hi)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
