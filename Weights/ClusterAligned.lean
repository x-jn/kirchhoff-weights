module

public import Weights.ClusterEnvelope
public import Weights.ClusterSignalGate

@[expose] public section

/-!
# Alignment with an arbitrary reference on the active labels

The comparison cost consists of the scalar input error, the flat to
packet correction, the parameter error, and the stiffness offset. Its
reference can be a nominal flight or the frozen active trajectory.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Arcs (Active Aligned stiffness)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (a : c.PacketSystem D r ν) {H δ ξ e : ℝ} {L : ℕ → support M → ℝ}
  {z : c.Path} {κ : ℕ → Packets D r → ℝ} {i : ℕ} {g : Packets D r}
  {A : Finset Label} {ε : support M → ℝ}
  {η : Label → ℝ} {f v : Label → ℝ → ℝ}

theorem aligned
    (m : (c.packetPath z κ).Window (ν := ν) (β := a.β) (T := a.T)
      (ρ := a.ρ) (c.marked a.start) c.N H L)
    (hi : i < c.N) (hθ : |a.θ i| = 1) (hδ : 0 < δ)
    (hr : δ^2 + energyFactor a.β H * (∑ j, tolerance (r j)) ≤ c.margin a.β z i)
    (hg : g ∈ Candidate.Tube D r)
    (hH : 2 ≤ H) (hA : A ⊆ support M) (hc : A.card ≤ 3)
    (hl : (c.marked a.start i).val ∈ A)
    (hρ : |a.ρ i| ≤ 1)
    (hp : ∀ l ∈ A, |a.labelRate i l| ≤ H)
    (hd : ∀ l ∈ A, a.labelDrag i l ∈ Icc 0 H)
    (hz : ∀ j : support M, j.val ∉ A → ‖c.read i j.val z‖ ≤ ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j)
    (ha : ∀ l ∈ A, |a.labelRate i l - η l| ≤ e)
    (hd' : ∀ l ∈ A, a.labelDrag i l ≤ e)
    (hin : ∀ l ∈ A, ‖c.state a.β a.θ z i l - (f l 0,v l 0)‖ ≤ ξ)
    (hsmall : markFactor a.β H δ * (∑ j, tolerance (r j)) + ξ ≤ e)
    (hoff : offsetLimit H a.T r ε ≤ e) :
    Active A (Damping.Arcs.ceiling H) a.T (a.labelRate i) (a.labelDrag i)
        (a.signalField z i g) (a.signalX z i g) (a.signalV z i g) ∧
    Aligned A a.T e (a.labelRate i) (a.labelDrag i) η 0
        (a.signalField z i g) (stiffness A a.β f)
        (a.signalX z i g) (a.signalV z i g) f v := by
  obtain ⟨hact,hshift⟩ := a.envelope m hi hθ hr hg hH hA hc hl hρ hp hd hz he
  refine ⟨hact,(abs_nonneg _).trans (ha _ hl),ha,?_,?_,?_⟩
  · intro l h
    simpa only [Pi.zero_apply,sub_zero,abs_of_nonneg (hd l h).1] using hd' l h
  · intro l h
    let j : support M := ⟨l,hA h⟩
    change ‖(byLabel (Weights.Cluster.position (a.curve z i g)) j.val 0,
      byLabel (Weights.Cluster.velocity (a.curve z i g)) j.val 0) - (f l 0,v l 0)‖ ≤ e
    rw [byLabel_apply,byLabel_apply,Weights.Cluster.position,Weights.Cluster.velocity,a.curve_initial]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (c.state a.β a.θ z i l) _).trans
      ((add_le_add (a.input_le m hi hθ hδ hr hg j) (hin l h)).trans hsmall)
  intro t ht
  rw [stiffness,add_sub_cancel_right]
  exact (hshift t ht).trans hoff

theorem marker_eq (z : c.Path) (g : Packets D r) (i : ℕ) (t : ℝ) :
    (a.signalX z i g (c.marked a.start (i+1)).val t,
      a.signalV z i g (c.marked a.start (i+1)).val t) = a.marker z i g t := by
  rw [signalX,signalV,byLabel_apply,byLabel_apply]
  rfl

omit [∀ j, IsProbabilityMeasure (ν j)] in
theorem labelRate_marked (i : ℕ) :
    a.labelRate i (c.marked a.start (i+1)).val = a.speed i := by
  rw [labelRate,byLabel_apply]
  rfl

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
