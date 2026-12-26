module

public import Weights.ClusterGate
public import Weights.ClusterStage

@[expose] public section

/-!
# Central arrivals on the trial box

Stopping the curve evaluated at its reconstructed input yields a
positive hit in the allotted interval. Its velocity has the prescribed
sign and stays clear of the spectral error at the next section.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Arcs (Hit)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {a : c.PacketSystem D r ν} {H B C : ℝ} {L : ℕ → support M → ℝ}
  {X : Type*} [TopologicalSpace X] {z : X → c.Path}
  {τ w m : ℕ → ℝ} {κ : X → ℕ → Packets D r → ℝ}

omit [TopologicalSpace X] in
theorem Stops.duration (h : a.Stops z τ w m κ) (i : ℕ) (hi : i < c.N) (x : X) :
    0 < (c.packetPath (z x) (κ x)).duration a.elastic a.damping a.time
      (c.marked a.start) a.θ i :=
  h.2.2 i hi x _

variable (q : a.Trials z κ L H B C) (h : a.Stops z τ w m κ)

include q h

theorem Trials.hit (x : X) {i : ℕ} (hi : i < c.N) :
    let y := c.packetPath (z x) (κ x)
    let j := c.marked a.start (i+1)
    let Z := y.trajectory a.elastic a.damping a.time (c.marked a.start) a.θ i
    Hit a.T (τ i) (w i) (a.θ (i+1)) (m i) (a.speed i)
      (fun t => (central (Z t) j).1) (fun t => (central (Z t) j).2)
      (y.duration a.elastic a.damping a.time (c.marked a.start) a.θ i) := by
  have hu := h.1 i hi x _ (q.inside x i hi.le)
  rw [← clip_eq hu.mem] at hu
  exact hu

theorem Trials.window_time {s t : ℝ} (x : X) {i : ℕ} (hi : i < c.N)
    (hs : s ≤ τ i - w i) (ht : τ i + w i ≤ t) :
    (c.packetPath (z x) (κ x)).duration a.elastic a.damping a.time
      (c.marked a.start) a.θ i ∈ Icc s t :=
  Icc_subset_Icc hs ht (Ioo_subset_Icc_self (q.hit h x hi).arrival)

theorem Trials.zero (x : X) (i : ℕ) (hi : i < c.N) :
    (a.response (z x) (κ x) i (c.omitted (i+1))).1 = 0 := by
  rw [← c.marked_val a.start hi,a.response_apply]
  exact (q.hit h x hi).zero

theorem Trials.velocity (hsmall : ∀ i < c.N,
      a.speed i * (3 * tolerance (r (c.marked a.start (i+1)))) ≤ m i)
    (x : X) (i : ℕ) (hi : i < c.N) :
    3 * tolerance (r (c.marked a.start (i+1))) ≤
      a.θ (i+1) * (a.response (z x) (κ x) i (c.omitted (i+1))).2 := by
  have hu := q.hit h x hi
  rw [← c.marked_val a.start hi,a.response_apply]
  have hp : 0 < a.speed i :=
    mul_pos (q.frequency (c.marked a.start (i+1))) ((q.scale x).unit i hi)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm (a.speed i) (a.θ (i+1))]
  exact (hsmall i hi).trans (hu.sign_speed _ (Ioo_subset_Icc_self hu.arrival))

theorem Trials.first {t₀ : ℝ}
    (ht : ∀ j < M, t₀ ≤ τ (Damping.Waits.middle c.short c.long c.out j) -
      w (Damping.Waits.middle c.short c.long c.out j))
    (x : X) (j : ℕ) (hj : j < M) :
    t₀ ≤ (c.packetPath (z x) (κ x)).duration a.elastic a.damping a.time
      (c.marked a.start) a.θ (Damping.Waits.middle c.short c.long c.out j) :=
  (ht j hj).trans (q.hit h x (Damping.Waits.middle_strictMono c.short c.long c.out hj)).arrival.1.le

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
