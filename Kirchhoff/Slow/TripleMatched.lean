module

public import Kirchhoff.Slow.TripleStep
public import Kirchhoff.Slow.RawLanding

@[expose] public section

/-!
# Physical realization on all three matched routes

The actual first-return arcs include all intermediate hits of the four
coordinates. The separation of physical times is uniform in the small
parameter, the route and the length of the repeated words. The two
endpoint clocks agree with the clocks on their shared planar supports.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kirchhoff.Slow.WordSolvers

open Itinerary Cascade Certificate.Symbolic
open ArcWord Chain Increments TripleFlight
open Estimate (Route)
open PhysicalLift (Order)

set_option maxRecDepth 4096

variable {h : AllRows} {j : Letter} {c f : ContDiffBump (0 : ℝ)}
  {ε m C J : ℝ} (P : Matched h j c f ε m C J)

theorem triple_orbit (r : Route)
    (hl : ∀ i, Flight.Landing (side j) (offset j) ((input h j).path ε r i)
      (ε, P.physical r i)) :
    TripleFlight.Orbit (side j) (offset j) ε ((input h j).path ε r) (P.physical r) :=
  ⟨hl, physical_advances P r⟩

theorem triple_orbit_eventually (h : AllRows) (j : Letter)
    (c : ContDiffBump (0 : ℝ)) (m : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {f C J} (P : Matched h j c f ε m C J) (r : Route),
      TripleFlight.Orbit (side j) (offset j) ε ((input h j).path ε r) (P.physical r) := by
  filter_upwards [flight_landing_near_eventually h j c m] with ε he f C J P r
  exact triple_orbit P r (fun i => (he P r i).self_of_nhds)

theorem physical_mem_allBoxes (hf : Fits h m ε) (r : Route) (i : ℤ) :
    (P.physical r i).1 ∈ Certificate.Physical.allBoxes := by
  have hp := position_le P hf r i
  rw [add_comm] at hp
  rw [P.physical_eq]
  exact Certificate.Physical.mem_allBoxes.mpr
    ⟨(input h j).path ε r i, chart_inBox hp⟩

theorem physical_aperture (r : Route) (i : ℤ) :
    ‖(P.physical r i).2‖ ≤ c.rIn + ‖((π / 2, 0) : Coordinates.Pair)‖ := by
  have h := (P.physical_inside r i).2.le
  rw [← unphase_phase (P.physical r i).2]
  exact (norm_add_le _ _).trans (add_le_add ((reflectVelocity_norm _).le.trans h) le_rfl)

theorem times_eventually (h : AllRows) (j : Letter) (c : ContDiffBump (0 : ℝ)) (m : ℝ) :
    ∃ d D : ℝ, 0 < d ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {f C J} (P : Matched h j c f ε m C J) (r : Route) (i : ℤ),
        times (side j) (offset j) ε (P.physical r) i ∈ Icc d D := by
  obtain ⟨d, D, hd, hu⟩ := duration_bounds (side j) (offset j)
    (c.rIn + ‖((π / 2, 0) : Coordinates.Pair)‖)
  refine ⟨d, D, hd, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hu, eventually_fits h m] with ε he hf f C J P r i
  exact he _ (physical_mem_allBoxes P hf r i) _ (physical_aperture P r i)

theorem initial_issuer (hf : Fits h m ε) (σ : Order) (i : ℤ) :
    initial σ (side j) ε (P.physical .issuer i) =
      Modal.liftState (support σ (side j) false) (Certificate.Physical.initial (point P .issuer i)) := by
  rw [physical_issuer P hf]
  exact initial_support _ _ _ _ ((issuer_orbit P hf).inBox i).x_pos

theorem initial_receiver (hf : Fits h m ε) (σ : Order) (i : ℤ) :
    initial σ (side j) ε (P.physical .receiver i) =
      Modal.liftState (support σ (side j) true)
        (Certificate.Physical.initial (point P .receiver i)) := by
  rw [physical_receiver P hf]
  exact initial_support _ _ _ _ ((receiver_orbit P hf).inBox i).x_pos

theorem clock_issuer (hf : Fits h m ε) :
    clock (times (side j) (offset j) ε (P.physical .issuer)) =
      Certificate.FlightTails.clock (before (dilation ε) j) (point P .issuer) := by
  rw [funext (physical_issuer P hf), ← active_before]
  apply clock_axis _ _ _ _ (active_pos j false ε 0)
  intro n
  exact Certificate.Physical.mem_allBoxes.mpr ⟨_, (issuer_orbit P hf).inBox n⟩

theorem clock_receiver (hf : Fits h m ε) :
    clock (times (side j) (offset j) ε (P.physical .receiver)) =
      Certificate.FlightTails.clock (after (dilation ε) j) (point P .receiver) := by
  rw [funext (physical_receiver P hf), ← active_after]
  apply clock_axis _ _ _ _ (active_pos j true ε 0)
  intro n
  exact Certificate.Physical.mem_allBoxes.mpr ⟨_, (receiver_orbit P hf).inBox n⟩

end Kirchhoff.Slow.WordSolvers
