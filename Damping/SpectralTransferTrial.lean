module

public import Damping.SpectralTransferSystem
public import Damping.SpectralTransferStep
public import Damping.SpectralTrialCompare
public import Weights.PhaseShotsSigned

@[expose] public section

/-!
# From physical packet trials to line tests

The model comparison uses the common stiffness estimate and the
stopping-time estimate once on each step, before introducing a test
frequency. The label can still be outside the finite support.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open Set MeasureTheory Cascade Weights.Cluster Weights.Phase
open Cascade.Directions (Op ofPairOp)
open Weights.Old (Period)
open Gevrey.Averaging (Admissible)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
  {D : support (M+1) → Param} {r : support (M+1) → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X]
  {f : X → c.Path} {k : X → ℕ → Packets D r → ℝ}
  {L : ℕ → support (M+1) → ℝ} {H B C : ℝ}
  {γ : ℝ → ℝ} {d : Label → ℝ} {e : ℕ → ℕ} {V : ℕ → ℝ}
  {a R α A L₀ C₀ G F I J : ℝ} {U : Label → ℕ → Op}

theorem external_close (q : g.Trials f k L H B C) (x : X)
    (ho : c.out = Weights.Phase.outgoing c.short c.long e)
    (h : Damping.Sparse.FrequencyBox a R g.β A L₀ C₀ d γ V c.short c.long)
    (hG : max A L₀ ≤ G) (hs : (G * total a R V c.long)^2 ≤ (2*1)⁻¹)
    (hF : 1 ≤ F) (hc : Damping.Arcs.ceiling H ≤ F)
    (ht : ∀ i < c.N, Admissible F (g.phaseTime (f x) (k x) i))
    (hold : ∀ m < M, ∀ s, c.center m ≤ s → s < c.center (m+1) →
      ∃ p : Period, g.TracksPeriod (f x) (k x) s F (I * c.trialWeight a R α V K s) p ∧
        ∀ i, U i s = ofPairOp (Damping.Transfer.reduced
          (Real.sqrt g.β * γ (d i) / d i) p (d i / Damping.Waits.freq R a (m/4))))
    (hnew : ∀ s, c.center M ≤ s → s < c.N →
      ∃ p : Period, g.TracksPeriod (f x) (k x) s F (J * c.trialWeight a R α V K s) p ∧
        ∀ i, U i s = ofPairOp (p.U (d i / Damping.Waits.freq R a (M/4)))) :
    StepClose a R α V c.short c.long e K M U (g.external a R g.β γ d (f x) (k x))
      (Damping.Clusters.Transfer.price a F G ((1+F)*I) ((1+F)*J) K) := by
  have hz (m : ℕ) : c.center m = middle c.short c.long e m := by
    rw [Clock.center,ho]
    rfl
  have hn : c.N = middle c.short c.long e (M+1) := hz _
  have hw : c.trialWeight a R α V K = weight a R α V c.short c.long (Weights.Phase.outgoing c.short c.long e) K M := by
    rw [trialWeight,ho]
  rw [external,hn,ho]
  apply Damping.Clusters.Transfer.step_close_of_periods h hG hs hF
  · intro s hu
    rw [← hn] at hu
    exact q.phaseValid x hu hc (ht s hu)
  · intro m hm s hl hr
    rw [← hz] at hl hr
    obtain ⟨p,hp,he⟩ := hold m hm s hl hr
    have hs' : s < c.N :=
      hr.trans_le ((Damping.Waits.middle_strictMono c.short c.long c.out).monotone
        (Nat.succ_le_succ hm.le))
    refine ⟨p,hp.valid,?_,he⟩
    rw [← hw,mul_assoc (1+F)]
    exact q.phaseClose x hs' hc hp
  intro s hl hr
  rw [← hz] at hl
  rw [← hn] at hr
  obtain ⟨p,hp,he⟩ := hnew s hl hr
  refine ⟨p,hp.valid,?_,he⟩
  rw [← hw,mul_assoc (1+F)]
  exact q.phaseClose x hr hc hp

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
