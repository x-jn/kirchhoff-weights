module

public import Kirchhoff.Slow.RawFlight
public import Kirchhoff.Slow.Landing
public import Kirchhoff.Slow.WordFlight

@[expose] public section

/-!
# Landing and the two distinguished planes of the matched trajectories

At each hit the signed return is the next lifted section state and
agrees with the corresponding genuine three-mode flow. The identity
holds on an open neighborhood, for all three routes and both splits.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Kirchhoff.Itinerary Kirchhoff.Cascade Kirchhoff.Certificate.Symbolic
open Set Filter Metric ArcWord Chain Increments
open Estimate (Route)
open scoped Topology

set_option maxRecDepth 4096

theorem mem_boxes {i : Node} {w : Point} (hw : ‖coords i w‖ ≤ Certificate.Section.radius) :
    w ∈ Section.boxes := by
  have hx := chart_inBox (i := i) hw
  rw [chart_coords] at hx
  obtain ⟨ha,hb⟩ := hx
  rw [Certificate.Section.widthReal, ite_eq_left rfl, abs_le] at ha hb
  apply mem_iUnion.mpr
  refine ⟨i, ⟨?_,?_⟩, ?_, ?_⟩ <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> linarith

theorem uniform_landing (s : Section.Side) (δ U : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ (i : Node) (z : RawOrbit.Space),
      ‖coords i z.1‖ ≤ Certificate.Section.radius → ‖phase z.2‖ ≤ U →
        ∀ᶠ d in 𝓝 ((ε,z) : Arc.Data), Flight.Landing s δ i d := by
  let q : Point := (Real.pi/2,0)
  obtain ⟨r,hr,hu⟩ := Flight.landing_boxes s δ (U + ‖q‖)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) hr] with ε he i z hw hy
  have hε : |ε| ≤ r := by simpa [mem_closedBall] using he
  have hz : ‖z.2‖ ≤ U + ‖q‖ := by
    have h := norm_add_le (reflectVelocity (phase z.2)) q
    rw [reflectVelocity_norm] at h
    rw [← unphase_phase z.2]
    exact h.trans (add_le_add hy le_rfl)
  exact (hu ε hε z.1 (mem_boxes hw) z.2 hz).mono fun _ h => h i

variable {h : AllRows} {j : Letter} {c f : ContDiffBump (0 : ℝ)}
  {ε m C J : ℝ}

theorem flight_landing_near_eventually (h : AllRows) (j : Letter)
    (c : ContDiffBump (0 : ℝ)) (m : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {f C J} (P : Matched h j c f ε m C J) (r : Route) (i : ℤ),
      ∀ᶠ z in 𝓝 (P.physical r i),
        Flight.Landing (side j) (offset j) ((input h j).path ε r i) (ε,z) := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [uniform_landing (side j) (offset j) c.rIn, eventually_fits h m]
    with ε hu hf f C J P r i
  have hw : ‖coords ((input h j).path ε r i) (P.physical r i).1‖ ≤
      Certificate.Section.radius := by
    rw [P.physical_eq, coords_chart, add_comm]
    exact position_le P hf r i
  exact ((continuous_const (y := ε)).prodMk continuous_id).continuousAt.eventually
    (hu _ _ hw (P.physical_inside r i).2.le)


variable (P : Matched h j c f ε m C J)

/-- The two end orbits are the prescribed fast section orbits on the
planes where one of the two neighboring modes is absent. -/
theorem physical_issuer (hf : Fits h m ε) (i : ℤ) :
    P.physical .issuer i = (point P .issuer i, PhysicalLift.axis false) := by
  apply Prod.ext
  · exact physical_corrected P .issuer i
  · rw [P.physical_eq]
    exact (congrArg unphase ((issuer_fixed P hf).2 i)).trans FastFlight.unphase_issuer

theorem physical_receiver (hf : Fits h m ε) (i : ℤ) :
    P.physical .receiver i = (point P .receiver i, PhysicalLift.axis true) := by
  apply Prod.ext
  · exact physical_corrected P .receiver i
  · rw [P.physical_eq]
    exact (congrArg unphase ((receiver_fixed P hf).2 i)).trans FastFlight.unphase_receiver

theorem landing_next (r : Route) (i : ℤ)
    (hl : Flight.Landing (side j) (offset j) ((input h j).path ε r i)
      (ε,P.physical r i)) :
    Flight.restore (side j) ((input h j).path ε r i)
      (Flight.terminal (side j) (offset j) (ε,P.physical r i)) =
      Section.embed (side j) Flight.β Flight.level (ε,P.physical r (i+1)) := by
  rw [physical_advances P r i]
  exact hl.restore_eq

theorem physical_next (r : Route) (i : ℤ) (σ : PhysicalLift.Order)
    (hl : Flight.Landing (side j) (offset j) ((input h j).path ε r i)
      (ε,P.physical r i)) :
    PhysicalLift.pack σ (Rotation.lift ε
        (Section.embed (side j) Flight.β Flight.level (ε,P.physical r (i+1)))) =
      Modal.reflectPairs (PhysicalLift.signs σ (side j) ((input h j).path ε r i))
        (Modal.flow Flight.β
          (PhysicalLift.frequencies σ (Flight.ν (side j)) (Flight.μ (side j)) (offset j) ε)
          (PhysicalLift.pack σ (Rotation.lift ε
            (Section.embed (side j) Flight.β Flight.level (ε,P.physical r i))))
          (Flight.duration (side j) (offset j) (ε,P.physical r i))) := by
  rw [physical_advances P r i]
  exact hl.physical σ

end Kirchhoff.Slow.WordSolvers
