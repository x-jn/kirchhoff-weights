module

public import Kirchhoff.Slow.PairedMatching
public import Kirchhoff.Slow.TripleMatched

@[expose] public section

/-!
# Physical orbits at the common detuning

The same fixed parameters give the three-mode solutions, their two-mode
endpoints and their exact repeated flight durations. On the two ends the
periods used by the incoming and outgoing constructions are identical.
-/

noncomputable section

open Set Metric
open scoped Topology

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Cascade Itinerary Estimate Certificate.Symbolic
open PhysicalLift (Order)
open ArcWord (side)
open TripleFlight (initial support times clock)

set_option maxRecDepth 4096

variable {w : AllRows} {ε : ℝ} (D : Paired w ε) (j : Letter)

theorem triple_orbit (r : Route) :
    TripleFlight.Orbit (side j) (offset j) ε (nodes w ε j r) (D.value j r) :=
  WordSolvers.triple_orbit (D.solution j) r (fun i => (D.regular j r i).self_of_nhds)

theorem clock_issuer :
    clock (times (side j) (offset j) ε (D.value j .issuer)) =
      Certificate.FlightTails.clock (before (dilation ε) j) (D.point j .issuer) :=
  WordSolvers.clock_issuer (D.solution j) D.fits

theorem clock_receiver :
    clock (times (side j) (offset j) ε (D.value j .receiver)) =
      Certificate.FlightTails.clock (after (dilation ε) j) (D.point j .receiver) :=
  WordSolvers.clock_receiver (D.solution j) D.fits

theorem initial_issuer (σ : Order) (i : ℤ) :
    initial σ (side j) ε (D.value j .issuer i) =
      Modal.liftState (support σ (side j) false) (Certificate.Physical.initial (D.point j .issuer i)) :=
  WordSolvers.initial_issuer (D.solution j) D.fits σ i

theorem initial_receiver (σ : Order) (i : ℤ) :
    initial σ (side j) ε (D.value j .receiver i) =
      Modal.liftState (support σ (side j) true) (Certificate.Physical.initial (D.point j .receiver i)) :=
  WordSolvers.initial_receiver (D.solution j) D.fits σ i

/-- A fixed compact set suffices for all routes and all integer hits.
On it the original unmodified first flight is defined and smooth. -/
theorem compact_flights :
    ∃ K : Set RawOrbit.Space, IsCompact K ∧ (∀ r i, D.value j r i ∈ K) ∧
      ∀ x ∈ K, Flight.Good (side j) (offset j) (ε, x) := by
  let b := D.cutoff j
  let A := closedBall (0 : Plane) b.f.rIn ×ˢ closedBall (0 : Plane) b.c.rIn
  let F := fun (i : Node) (p : RawOrbit.Space) => (chart i p.1, Increments.unphase p.2)
  have hA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF (i : Node) : Continuous (F i) := by
    have hu : Continuous Increments.unphase :=
      Increments.reflectVelocity.continuous.add continuous_const
    exact ((FastFlight.chart_smooth i).continuous.comp continuous_fst).prodMk
      (hu.comp continuous_snd)
  refine ⟨⋃ i : Node, F i '' A, isCompact_iUnion fun i => hA.image (hF i), ?_, ?_⟩
  · intro r n
    have hx := (D.solution j).physical_inside r n
    let x := D.value j r n
    let i := nodes w ε j r n
    have hw : ‖coords i x.1‖ ≤ b.f.rIn := hx.1.le
    have hy : ‖Increments.phase x.2‖ ≤ b.c.rIn := hx.2.le
    refine mem_iUnion.mpr ⟨i, (coords i x.1, Increments.phase x.2),
      ⟨by simpa [mem_closedBall] using hw, by simpa [mem_closedBall] using hy⟩, ?_⟩
    simp [F, x]
  · intro x hx
    obtain ⟨i, ⟨y, hy, rfl⟩⟩ := mem_iUnion.mp hx
    exact (D.ready j).flight i y.1 y.2 (by simpa [mem_closedBall] using hy.1)
      (by simpa [mem_closedBall] using hy.2)

theorem time_bounds :
    ∃ d u : ℝ, 0 < d ∧ ∀ r i, times (side j) (offset j) ε (D.value j r) i ∈ Icc d u := by
  obtain ⟨K, hK, hv, hg⟩ := D.compact_flights j
  have hn : K.Nonempty := ⟨_, hv .issuer 0⟩
  have hc : ContinuousOn (fun x => Flight.duration (side j) (offset j) (ε, x)) K :=
    fun _ hx => ((hg _ hx).timeSmooth.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨x, hx, hl⟩ := hK.exists_isMinOn hn hc
  obtain ⟨y, _, hu⟩ := hK.exists_isMaxOn hn hc
  exact ⟨_, _, (hg x hx).flight.spec.pos, fun r i => ⟨hl (hv r i), hu (hv r i)⟩⟩

private theorem duration_of_clock {τ : ℤ → ℝ} {h : Nearby.Freq} {a : ℤ → Plane}
    {k : ℕ} (he : clock τ = Certificate.FlightTails.clock h a)
    (hp : Function.Periodic a (k : ℤ)) :
    (∑ n ∈ Finset.range (2 * k), τ n) = fullTime h a k := by
  have hn (m : ℕ) : clock τ (m : ℤ) = ∑ n ∈ Finset.range m, τ n := by
    simp [clock]
  rw [← hn, he, Certificate.FlightTails.clock_nat, fullTime, Certificate.FlightTails.clock_nat,
    two_mul, Finset.sum_range_add, two_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Nat.cast_add, add_comm, hp]

theorem issuer_duration :
    (∑ n ∈ Finset.range (2 * pastHits j), Flight.duration (side j) (offset j)
      (ε, D.value j .issuer n)) =
      fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j) :=
  duration_of_clock (D.clock_issuer j) (D.issuer_shadow j).periodic

theorem receiver_duration :
    (∑ n ∈ Finset.range (2 * futureHits w ε j), Flight.duration (side j) (offset j)
      (ε, D.value j .receiver n)) =
      fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j) :=
  duration_of_clock (D.clock_receiver j) (D.receiver_shadow j).periodic

theorem issuer_flow_period (σ : Order) :
    0 < fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j) ∧
      Function.Periodic (Modal.flow Flight.β (TripleFlight.freq σ (side j) (offset j) ε)
        (initial σ (side j) ε (D.value j .issuer 0)))
        (fullTime (before (dilation ε) j) (D.point j .issuer) (pastHits j)) := by
  have hp := (D.triple_orbit j .issuer).doubled_period σ
    (Int.natCast_pos.mpr (D.issuer_shadow j).pos)
    (by simpa only [zero_add] using D.issuer_periodic j 0)
  rw [D.clock_issuer] at hp
  exact hp

theorem receiver_flow_period (σ : Order) :
    0 < fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j) ∧
      Function.Periodic (Modal.flow Flight.β (TripleFlight.freq σ (side j) (offset j) ε)
        (initial σ (side j) ε (D.value j .receiver 0)))
        (fullTime (after (dilation ε) j) (D.point j .receiver) (futureHits w ε j)) := by
  have hp := (D.triple_orbit j .receiver).doubled_period σ
    (Int.natCast_pos.mpr (D.receiver_shadow j).pos)
    (by simpa only [zero_add] using D.receiver_periodic j 0)
  rw [D.clock_receiver] at hp
  exact hp

/-- Every physical instant belongs to one of the unmodified lifted arcs.
Taking the left endpoint and excluding the right one gives a unique
integer even when the instant itself is a section hit. -/
theorem physical_partition (r : Route) (σ : Order) (t : ℝ) :
    let z := D.value j r
    let τ := times (side j) (offset j) ε z
    let f := TripleFlight.freq σ (side j) (offset j) ε
    ∃! n : ℤ, t - clock τ n ∈ Ico 0 (τ n) ∧
      Modal.flow Flight.β f (initial σ (side j) ε (z 0)) t =
        Modal.reflectPairs (TripleFlight.orientation σ (side j) (nodes w ε j r) n)
          (PhysicalLift.pack σ (Rotation.lift ε (Flight.arc (side j) (offset j) (ε, z n)
            (t - clock τ n)))) := by
  intro z τ f
  obtain ⟨d, _, hd, hb⟩ := D.time_bounds j
  obtain ⟨n, hn, hu⟩ := TripleFlight.containing hd (fun i => (hb r i).1) t
  have he (k : ℤ) : t - clock τ k ∈ Ico 0 (τ k) ↔ clock τ k ≤ t ∧ t < clock τ (k + 1) := by
    rw [TripleFlight.clock_succ, mem_Ico, sub_nonneg, sub_lt_iff_lt_add, add_comm (τ k)]
  have ht := (he n).mpr hn
  refine ⟨n, ⟨ht, ?_⟩, fun k hk => hu k ((he k).mp hk.1)⟩
  have ha := (D.triple_orbit j r).physical_arc σ n (t := t - clock τ n) ⟨ht.1, ht.2.le⟩
  change Modal.flow Flight.β f (initial σ (side j) ε (z 0))
    (clock τ n + (t - clock τ n)) = _ at ha
  rw [show clock τ n + (t - clock τ n) = t by ring] at ha
  exact ha

end Kirchhoff.Slow.Chain.Pattern.Paired

namespace Kirchhoff.Slow.Chain.Pattern

open Cascade Estimate Certificate.Symbolic TripleFlight
open ArcWord (side)

/-- Once the planar certificate holds, both replacements are realized at
one common detuning by true unforced three-mode solutions. The initial
phases and all flight times come from the same matched trajectories. -/
theorem realized (w : AllRows) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ D : Paired w ε, ∀ j : Letter, ∀ r : Route,
      ∀ σ : PhysicalLift.Order,
      let f := TripleFlight.freq σ (side j) (offset j) ε
      let x := initial σ (side j) ε ∘ D.value j r
      let τ := times (side j) (offset j) ε (D.value j r)
      Signed σ (side j) (Paired.nodes w ε j r) Flight.β f x τ ∧
      (∀ t, Modal.energy Flight.β (Modal.flow Flight.β f (x 0) t) = Flight.level) ∧
      Filter.Tendsto (clock τ) Filter.atBot Filter.atBot ∧
      Filter.Tendsto (clock τ) Filter.atTop Filter.atTop := by
  filter_upwards [paired w] with ε he
  obtain ⟨D⟩ := he
  refine ⟨D, fun j r σ => ?_⟩
  obtain ⟨d, _, hd, hb⟩ := D.time_bounds j
  have ho := D.triple_orbit j r
  exact ⟨ho.signed σ, ho.energy σ, clock_atBot hd (fun i => (hb r i).1),
    clock_atTop hd (fun i => (hb r i).1)⟩

end Kirchhoff.Slow.Chain.Pattern
