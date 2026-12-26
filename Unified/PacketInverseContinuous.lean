module

public import Unified.PacketSampleSource
public import Unified.BootstrapRadius

@[expose] public section

/-!
# Continuous evaluation of the active target with packet corrections

In particular, the terminal input depends on all errors reconstructed
through the last stop. This does not require a terminal flight.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open Cascade Cascade.EdgeTypes MeasureTheory Weights.Cluster
open Bootstrap (evaluate Reference)
open scoped NNReal

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {H B C : ℝ} {L : ℕ → support M → ℝ}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → Packets D r → ℝ}

theorem errorMap_continuous (q : g.Trials z κ L H B C) {j : ℕ} (hj : j ≤ c.N) :
    Continuous (fun x => g.error (z x) (κ x) j) := by
  have ha := Candidate.continuous_errors (N := c.N)
    (u := fun x => c.packetPath (z x) (κ x)) g.elastic g.damping g.time
    (c.marked g.start) g.θ (fun _ => {p : X × Packets D r | p.2 ∈ Candidate.Tube D r})
    (fun i _ => continuous_pi fun k => (c.read i k.val).continuous.comp q.path)
    (fun i _ => (c.continuous_energyAt i).comp q.path) q.clock (fun i hi x => q.inside x i hi.le)
  exact ha.2 j hj

theorem pointMap_continuous (q : g.Trials z κ L H B C) {j : ℕ} (hj : j ≤ c.N) :
    Continuous (fun x => g.point (z x) (κ x) j) :=
  continuous_restored ν (c.marked g.start j) (g.θ j) g.β
    ((c.continuous_energyAt j).comp q.path)
    (continuous_pi fun k => (c.read j k.val).continuous.comp q.path) (q.errorMap_continuous hj)

theorem source_continuous (q : g.Trials z κ L H B C) (e : Fin M) (i : c.Time e) :
    Continuous (fun x => g.sourceParams (z x) (κ x) e i) := by
  let j := c.stamp e i
  have hj : j ≤ c.N := c.stamp_le e i
  have hp := q.pointMap_continuous hj
  have hv := q.errorMap_continuous hj
  have hu := assemble_continuous (continuous_pi_iff.mp hp) hv
  have hc := (continuous_coefficient ν g.β).comp hu
  have hx : Continuous (fun x => activeX (packetActive e) (g.point (z x) (κ x) j)) :=
    continuous_finsetSum _ fun k _ => ((continuous_pi_iff.mp hp k).fst.pow 2)
  have hy : Continuous (fun x => activeV (packetActive e) (g.point (z x) (κ x) j)) :=
    continuous_finsetSum _ fun k _ => ((continuous_pi_iff.mp hp k).snd.pow 2)
  have h₁ : Continuous (fun x => (g.sourceParams (z x) (κ x) e i).1) := by
    exact (hc.sub hx).congr fun x => (eq_sub_of_add_eq (parameters_coefficient ν _ _ _ _)).symm
  have h₂ : Continuous (fun x => (g.sourceParams (z x) (κ x) e i).2) := by
    simp_rw [sourceParams,parameters_energy]
    exact hy.add ((h₁.mul hx).add (continuous_const.mul (hx.pow 2)))
  exact h₁.prodMk h₂

theorem target_continuous (q : g.Trials z κ L H B C)
    {P : Reference c.m S (ℝ × ℝ)} {Q : Set (ℝ × ℝ)} {α A : ℝ}
    (hp : Bootstrap.Regular P I α A Q) (hA : 0 ≤ A)
    (hq : ∀ x e i, g.sourceParams (z x) (κ x) e i ∈ Q) :
    Continuous (fun x => evaluate P (g.sourceParams (z x) (κ x))) := by
  refine continuous_pi fun e => continuous_pi fun i => continuous_pi fun j => ?_
  let v := Cascade.UniformInverse.Profile.weight α (Wiring.external I (c.m.kind e)) i.val j
  have hv : 0 ≤ v := (Cascade.UniformInverse.Profile.weight_pos ..).le
  have hl : LipschitzOnWith (⟨v*A,mul_nonneg hv hA⟩ : ℝ≥0)
      (fun u => P e i u j) Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm]
    exact hp e i j x hx y hy
  exact hl.continuousOn.comp_continuous (q.source_continuous e i) (fun x => hq x e i)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
