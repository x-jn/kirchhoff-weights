module

public import Unified.PacketArcFrozen
public import Unified.PacketArcTrial

@[expose] public section

/-!
# The measured parameter and the observed output on a trial

The sign of the shifted root implies the sign of the marked
velocity by the reserve on the tube. This gives exact initial
agreement for the ideal flight at the measured parameter.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster Arc
open Cascade.EdgeTypes (I)
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path} {κ : X → ℕ → Packets D r → ℝ}
    {L : ℕ → support M → ℝ} {H B C δ τ u m : ℝ}
    (q : g.Trials z κ L H B C)

namespace Trials

include q

theorem signed_centre (x : X) {n : ℕ} (hn : n < c.N)
    (hr : δ^2 + energyFactor g.β H * (∑ j, tolerance (r j)) ≤ c.margin g.β (z x) n)
    (ht : tolerance (r (c.marked g.start n)) ≤ δ) :
    0 ≤ g.θ n * (central (g.arc (z x) (κ x) n 0) (c.marked g.start n)).2 := by
  rw [g.initialPoint]
  exact centre_sign (q.sign n hn.le) (q.orientation x hn hr)
    ((meanV_bound _ _ _).trans (((q.inside x n hn.le) _).trans ht))

theorem marked_bound (x : X) {n : ℕ} (hn : n < c.N) (hH : 2 ≤ H) (j : support M) :
    ‖central (g.arc (z x) (κ x) n 0) j‖ ≤ Damping.Arcs.ceiling H := by
  have h0 : g.arc (z x) (κ x) n 0 = Weights.Cluster.assemble (g.point (z x) (κ x) n) (g.error (z x) (κ x) n) :=
    (c.packetPath (z x) (κ x)).trajectory_initial g.elastic g.damping g.time
      (c.marked g.start) g.θ _
  rw [h0]
  exact ((q.window x).profile n hn).initial_marked hH ((q.window x).unit n hn)
    ((q.section_energy x hn).trans_le ((q.window x).energy n hn))
    (q.inside x n hn.le) (q.small x hn) j


theorem offset_source (x : X) (e : Fin M) {i j : c.Time e} (hj : j.val = i.val + 1)
    (h : g.faceAt (z x) (κ x) e i j (Damping.Arcs.ceiling H) τ u m)
    {K : ℝ} {cut : support M → ℝ}
    (hH : 2 ≤ H) (hK : 0 ≤ K)
    (hs : ∀ l, 0 ≤ (D l).2 * g.ρ (c.stamp e i))
    (hρ : g.ρ (c.stamp e i) ≤ 1)
    (hr : ∀ l, 1 ≤ r l) (hu : ∀ l, |(D l).1| ≤ K * r l)
    (hp : ∀ l : support M, l.val ∉ activeAt e.val →
      ‖c.read (c.stamp e i) l.val (z x)‖ ≤ 2*cut l)
    (he : ∀ l, tolerance (r l) ≤ cut l) (hε : ∀ l, cut l ≤ 1)
    (hm : ∑ l, r l * cut l ≤ 1) :
    ∀ t ∈ Icc 0 g.T,
      |(reading ν (packetActive e) g.β (g.arc (z x) (κ x) (c.stamp e i) t)).1 -
        (g.sourceParams (z x) (κ x) e i).1| ≤
          driftPrice (Damping.Arcs.ceiling H) g.T K * g.ρ (c.stamp e i) := by
  let n := c.stamp e i
  have hi : n < c.N := (c.stamp_succ e hj).symm.trans_le (c.stamp_le e j)
  have h0 : g.arc (z x) (κ x) n 0 =
      Weights.Cluster.assemble (g.point (z x) (κ x) n) (g.error (z x) (κ x) n) :=
    (c.packetPath (z x) (κ x)).trajectory_initial g.elastic g.damping g.time
      (c.marked g.start) g.θ _
  have ho (l : support M) : ‖oscillation (g.arc (z x) (κ x) n 0) l‖ ≤ 2*tolerance (r l) := by
    rw [h0]
    exact (oscillation_bound _ _ l).trans (mul_le_mul_of_nonneg_left
      (q.inside x n hi.le l) zero_le_two)
  have hb (l : support M) (hl : l ∉ packetActive e) :
      ‖central (g.arc (z x) (κ x) n 0) l‖ ≤ 2*cut l := by
    have hn := mt mem_packetActive.mpr hl
    have hne : l ≠ c.marked g.start n := by
      rintro rfl
      exact hn ((g.marked_input e i) ▸ (c.inputAxis e i).property)
    rw [g.initialPoint,g.point_other _ _ _ _ hne]
    exact hp l hn
  rw [g.sourceParams_eq]
  exact fun t ht => h.solves.offset_drift h.active.control (g.damping n) hs hK
    ((q.scale x).unit _ hi).le hρ hr hu (q.marked_bound x hi hH) ho hb he hε hm ht


theorem measured_output (x : X) (hz : c.Matches (z x)) (α : ℝ)
    (e : Fin M) {i j : c.Time e} (hj : j.val = i.val + 1)
    (h : g.faceAt (z x) (κ x) e i j (Damping.Arcs.ceiling H) τ u m)
    {Q : Pair} {η : Label → ℝ} {ε B' : ℝ}
    (b : IdealStop (activeAt e.val) H g.T τ u (g.θ (c.stamp e i+1)) m
      Q.1 Q.2 (g.θ (c.stamp e i)) (c.inputAxis e i) (c.inputAxis e j) η
      (ActiveSlots.pad (c.retainActive e i) ((z x).1 e i)))
    (hQ : Q = g.sourceParams (z x) (κ x) e i)
    (hr : δ^2 + energyFactor g.β H * (∑ j, tolerance (r j)) ≤
      c.margin g.β (z x) (c.stamp e i))
    (ht : tolerance (r (c.marked g.start (c.stamp e i))) ≤ δ)
    (hρ : ∀ k ∈ activeAt e.val, |g.labelRate (c.stamp e i) k - η k| ≤ ε)
    (hd : ∀ k ∈ activeAt e.val, g.labelDrag (c.stamp e i) k ≤ ε)
    (hv : ∀ v ∈ Icc 0 g.T, |(reading ν (packetActive e) g.β
      (g.arc (z x) (κ x) (c.stamp e i) v)).1 - Q.1| ≤ ε)
    (hB : StoppedSignal.outputFactor (Damping.Arcs.ceiling H) g.T *
      (StoppedSignal.alignFactor (Damping.Arcs.ceiling H) g.T m * ε) ≤ B') :
    Weights.Inverse.OutputComparison
      (UniformInverse.Profile.weight α (Wiring.external I (c.m.kind e)) i.val)
      ((z x).1 e i) (c.report (g.response (z x) (κ x)) e i)
      (b.signal.reads (c.retainActive e j)) B' := by
  have hi : c.stamp e i < c.N := (c.stamp_succ e hj).symm.trans_le (c.stamp_le e j)
  rw [g.face_report _ _ e hj h]
  refine h.frozen_output b (c.slots α e hj) rfl (g.marked_input e i) ?_ (q.sign _ hi.le)
    (q.signed_centre x hi hr ht) (hQ.trans (g.sourceParams_eq _ _ _ _)) hρ hd hv hB
  rw [g.initialPoint,g.trimmed _ _ hi.le]
  exact g.chartAt _ _ hz e i h.included

end Trials
end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
