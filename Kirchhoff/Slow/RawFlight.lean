module

public import Kirchhoff.Slow.RawMatching
public import Kirchhoff.Slow.FlightLinks
public import Kirchhoff.Slow.FlightSmooth
public import Kirchhoff.Slow.WordMargins
public import Kirchhoff.Slow.Grouping

@[expose] public section

/-!
# First returns along the matched two-sided trajectories

Before taking the detuning small, the limiting schedule and a slow
aperture are fixed. Compactness of this aperture times the planar boxes
gives genuine first flights simultaneously at every elementary hit.
The sign of the high pair is the prescribed sign of the source node.
-/

noncomputable section

namespace Kirchhoff.Slow.WordSolvers

open Kirchhoff.Itinerary Kirchhoff.Cascade Kirchhoff.Certificate.Symbolic
open Set Filter Metric ArcWord Chain Increments
open Estimate (Route)
open scoped Topology ContDiff

set_option maxRecDepth 4096

/-- The same map is used throughout every word and at a switch. -/
def physicalMap (j : Letter) (ε : ℝ) : Node → RawOrbit.Space → RawOrbit.Space :=
  RawOrbit.raw (Flight.fast (side j) (offset j))
    (fun _ => Flight.increment (side j) (offset j)) ε

/-- Common first-flight domain, thickened in all spatial coordinates.
No bound on the number of words is used. -/
theorem uniform_flight (s : Section.Side) (δ U : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Node, ∀ w : Point, ‖w‖ ≤ Certificate.Section.radius →
      ∀ y : Point, ‖y‖ ≤ U →
        ∀ᶠ d in 𝓝 ((ε, chart i w, unphase y) : Arc.Data), Flight.Good s δ d := by
  let K := closedBall (0 : Point) Certificate.Section.radius ×ˢ closedBall (0 : Point) U
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let A := fun (i : Node) (q : Arc.Data) => (q.1, chart i q.2.1, unphase q.2.2)
  have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Node, ∀ x ∈ K,
      ∀ᶠ d in 𝓝 (A i (ε,x)), Flight.Good s δ d := by
    refine eventually_all.mpr fun i => hK.eventually_forall_of_forall_eventually ?_
    intro x hx
    have hm := chart_inBox (i := i) (z := x.1) (by simpa [mem_closedBall] using hx.1)
    have hz := Flight.good_near s δ hm.x_pos
      (lt_trans (by norm_num) hm.high_pair) (unphase x.2)
    have hA : Continuous (A i) := by unfold A chart unphase; fun_prop
    exact (hA.continuousAt (x := (0,x))).eventually (eventually_eventually_nhds.mpr hz)
  filter_upwards [h] with ε hε i w hw y hy
  exact hε i (w,y) ⟨by simpa [mem_closedBall] using hw, by simpa [mem_closedBall] using hy⟩

variable {h : AllRows} {j : Letter} {c f : ContDiffBump (0 : ℝ)}
  {ε m C J : ℝ}

abbrev Matched (h : AllRows) (j : Letter) (c f : ContDiffBump (0 : ℝ))
    (ε m C J : ℝ) : Prop :=
  (input h j).Prepared c f (FastFlight.T (side j) (offset j))
    (table (side j) (offset j)) ε m C J


section Along

variable (P : Matched h j c f ε m C J)

theorem physical_corrected (r : Route) (i : ℤ) :
    (P.physical r i).1 = corrected h ((input h j).σ ε r) (P.solution r).1 i := by
  rw [P.physical_eq]
  simp only [corrected, add_comm ((P.solution r).1 i)]
  rfl

theorem physical_advances (r : Route) (i : ℤ) :
    P.physical r (i+1) =
      physicalMap j ε ((input h j).path ε r i) (P.physical r i) :=
  P.advances rfl (G := fun _ => Flight.increment (side j) (offset j))
    (fun _ _ _ => rfl) r i

theorem physical_differentiable (r : Route) (i : ℤ) :
    DifferentiableAt ℝ (physicalMap j ε ((input h j).path ε r i)) (P.physical r i) :=
  P.differentiable rfl (G := fun _ => Flight.increment (side j) (offset j))
    (fun _ _ _ => rfl) r i

theorem physical_bounded (r : Route) :
    ∃ R, ∀ i, ‖fderiv ℝ (physicalMap j ε ((input h j).path ε r i)) (P.physical r i)‖ ≤ R :=
  P.bounded rfl (G := fun _ => Flight.increment (side j) (offset j))
    (fun _ _ _ => rfl) le_rfl r

theorem physical_inverse (r : Route) :
    ∃ K, Bilateral.HasInverse
      (fun i => fderiv ℝ (physicalMap j ε ((input h j).path ε r i)) (P.physical r i))
      (fun _ => 1) K :=
  P.inverse rfl (G := fun _ => Flight.increment (side j) (offset j))
    (fun _ _ _ => rfl) r

theorem physical_sampled (r : Route) (s : Matching.Partition) {N : ℕ}
    (hN : ∀ k, s.length k ≤ N) :
    ∃ K, Bilateral.HasInverse
      (fun k => fderiv ℝ (s.flights (physicalMap j ε ∘ (input h j).path ε r) k)
        (P.physical r (s.start k))) (fun _ => 1) K := by
  obtain ⟨K,hK⟩ := physical_inverse P r
  obtain ⟨_,hR⟩ := physical_bounded P r
  exact ⟨K, s.sampled_inverse (F := physicalMap j ε ∘ (input h j).path ε r)
    (physical_advances P r) (physical_differentiable P r) hK hR hN⟩

end Along


theorem physical_terminal (j : Letter) (ε : ℝ) (i : Node) {z : RawOrbit.Space}
    (hf : Flight.Exists (side j) (offset j) (ε,z)) :
    physicalMap j ε i z = (Flight.fast (side j) (offset j) i (ε,z),
      (Flight.terminal (side j) (offset j) (ε,z)).1.2) :=
  Prod.ext rfl hf.update.symm

/-- The threshold is uniform in the route, the number of hits, and the
other cutoff constants. The two radii affecting it are fixed first. -/
theorem flight_good_near_eventually (h : AllRows) (j : Letter)
    (c : ContDiffBump (0 : ℝ)) (m : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {f C J} (P : Matched h j c f ε m C J) (r : Route) (i : ℤ),
      ∀ᶠ z in 𝓝 (P.physical r i), Flight.Good (side j) (offset j) (ε,z) := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [uniform_flight (side j) (offset j) c.rIn, eventually_fits h m]
    with ε hu hf f C J P r i
  have hw := hf ((input h j).σ ε r) i _ (((P.solution r).1.norm_coe_le_norm i).trans (P.box r).1)
  rw [add_comm] at hw
  have hm : ‖(P.solution r).1 i + (input h j).base ε r i‖ ≤ Certificate.Section.radius :=
    hw.le
  have hy := (P.inside r i).2.le
  rw [P.physical_eq]
  exact ((continuous_const (y := ε)).prodMk continuous_id).continuousAt.eventually
    (hu ((input h j).path ε r i) _ hm _ hy)

theorem flight_good_eventually (h : AllRows) (j : Letter)
    (c : ContDiffBump (0 : ℝ)) (m : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {f C J} (P : Matched h j c f ε m C J) (r : Route) (i : ℤ),
      Flight.Good (side j) (offset j) (ε,P.physical r i) := by
  filter_upwards [flight_good_near_eventually h j c m] with ε hε f C J P r i
  exact (hε P r i).self_of_nhds

end Kirchhoff.Slow.WordSolvers
