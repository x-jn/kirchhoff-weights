module

public import Unified.PacketPastDriftCost
public import Unified.PacketSampleArc
public import Weights.ClusterForecastSide

@[expose] public section

/-!
# Reading variation on one matched flight

At a middle the final reading below keeps the same active set as
the launch. Agreement identifies the entire packet, including the
omitted velocity and the corrections, at that last reading.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials

open MeasureTheory Cascade Weights.Cluster

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ}
    {H B C w F : ℝ}

theorem reading_step (q : g.Trials f k L H B C) (x : X)
    (ha : (c.packetPath (f x) (k x)).Agreement g.elastic g.damping g.time
      (c.marked g.start) g.θ c.N)
    (e : Fin M) {i j : c.Time e} (hij : j.val = i.val+1)
    (hA : (packetActive e).card ≤ 3) (hF : 0 ≤ F)
    (hσ : ∀ l, 0 ≤ (D l).2 * g.ρ (c.stamp e i))
    (hu : g.ρ (c.stamp e i) ≤ 1)
    (hr : ∀ l, 1 ≤ r l) (hf : ∀ l, |(D l).1| ≤ F*r l)
    {ε : support M → ℝ}
    (hp : ∀ l ∉ packetActive e, ‖g.point (f x) (k x) (c.stamp e i) l‖ ≤ ε l)
    (he : ∀ l, tolerance (r l) ≤ ε l) (hε : ∀ l, ε l ≤ 1)
    (hm : ∑ l, r l * ε l ≤ 1) (hw : g.ρ (c.stamp e i) ≤ w)
    (hdrag : ∀ l ∈ packetActive e, |(D l).2 * g.ρ (c.stamp e i)| ≤ 2*w) :
    dist (g.sourceParams (f x) (k x) e i) (g.sourceParams (f x) (k x) e j) ≤
      w * packetDrift (Damping.Arcs.ceiling H) g.T F := by
  let z := c.packetPath (f x) (k x)
  let n := c.stamp e i
  have hn : n < c.N := (c.stamp_succ e hij).symm.trans_le (c.stamp_le e j)
  have hjoin : g.arc (f x) (k x) (c.stamp e j) 0 =
      g.arc (f x) (k x) n (g.phaseTime (f x) (k x) n) := by
    rw [c.stamp_succ e hij]
    exact (ha.joins n hn).symm
  have hc : central (g.arc (f x) (k x) n 0) = g.point (f x) (k x) n :=
    z.central_initial g.elastic g.damping g.time (c.marked g.start) g.θ n
  rw [g.sourceParams_eq _ _ e i,g.sourceParams_eq _ _ e j,hjoin]
  refine (z.trajectory_solves g.elastic g.damping g.time (c.marked g.start) g.θ n).parameter_drift
    (q.sampled_control x hn) (g.damping n) hσ hF ((q.scale x).unit _ hn).le hu hr hf
    ?_ ?_ ?_ he hε hm hA hw hdrag (g.phaseTime_mem _ _ n)
  · intro l
    change ‖central (g.arc (f x) (k x) n 0) l‖ ≤ _
    rw [hc]
    have hh := ((q.window x).profile n hn).one
    exact (q.point_size x hn l).trans
      (le_trans (by nlinarith only [hh]) (Damping.Arcs.ceiling_upper hh))
  · intro l
    change ‖oscillation (g.arc (f x) (k x) n 0) l‖ ≤ _
    rw [arc,Candidate.trajectory_initial]
    exact (oscillation_bound _ _ l).trans
      (mul_le_mul_of_nonneg_left (q.inside x n hn.le l) zero_le_two)
  intro l hl
  change ‖central (g.arc (f x) (k x) n 0) l‖ ≤ _
  rw [hc]
  exact (hp l hl).trans (le_mul_of_one_le_left ((tolerance_pos _).le.trans (he l)) one_le_two)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem.Trials
