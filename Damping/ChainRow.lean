module

public import Damping.ChainAxis
public import Damping.ChainUniform

@[expose] public section

noncomputable section
namespace Damping.Chain

open Kirchhoff Kirchhoff.Modal Kirchhoff.Slow Kirchhoff.Cascade
open Kirchhoff.Certificate.Symbolic (Plane AllRows chart chart_inBox coords coords_chart chart_coords)
open Kirchhoff.Itinerary (Node Word)
open Kirchhoff.Slow.Chain (offset)
open Kirchhoff.Slow.ArcWord (side)
open Kirchhoff.Slow.Increments (phase unphase phase_unphase unphase_phase)
open Filter Set Metric
open scoped Topology
set_option maxRecDepth 4096

variable {i : Node} {z : Plane}

theorem source_ne (j : Letter) (p : Params)
    (hz : Certificate.Section.InBox i true p.2.1.1 p.2.1.2)
    (hg : Flight.Good (side j) (offset j) p) :
    rad (entry (source j p) 2) ≠ 0 := by
  cases j with
  | F =>
    change p.2.1.1^2 + p.2.1.2^2 ≠ 0
    exact (lt_trans (by norm_num : (0:ℝ) < (1/10)^2) hz.high_pair).ne'
  | G =>
    change (Slow.Section.root .high Flight.β Flight.level p)^2 + (0:ℝ)^2 ≠ 0
    rw [zero_pow (by decide : 2 ≠ 0), add_zero]
    exact pow_ne_zero _ hg.valid.positive.ne'

theorem continuousAt_source (j : Letter) {p : Params} (hg : Flight.Good (side j) (offset j) p) :
    ContinuousAt (source j) p := by
  let e := Slow.Section.embed (side j) Flight.β Flight.level
  have he : ContinuousAt e p := hg.valid.smooth.continuousAt
  have hv : 0 < Coordinates.sq (e p).1.1 := by
    have h := (hg.flight.spec.solves 0 Set.left_mem_uIcc).1.1
    rw [hg.flight.spec.start] at h
    exact h
  have hu : ContinuousAt (fun x : Params =>
      Coordinates.aux x.1 (e x).1.1 (e x).1.2.2) p := by
    have hq := he.fst.fst
    have hs : ContinuousAt (fun x => Coordinates.sq (e x).1.1) p :=
      (hq.fst.pow 2).add (hq.snd.pow 2)
    exact ((continuousAt_fst.mul he.fst.snd.snd).div hs hv.ne').smul
      (hq.snd.neg.prodMk hq.fst)
  have hl : ContinuousAt (fun x : Params => Rotation.lift x.1 (e x)) p := by
    have hc := Real.continuous_cos.continuousAt.comp' he.fst.snd.fst
    have hs := Real.continuous_sin.continuousAt.comp' he.fst.snd.fst
    exact (((hc.smul he.fst.fst).sub (hs.smul hu)).prodMk
      ((hs.smul he.fst.fst).add (hc.smul hu))).prodMk he.snd
  exact (PhysicalLift.packMap 1).continuous.continuousAt.comp' hl

theorem continuousAt_row (j : Letter) (hz : Certificate.Section.InBox i true z.1 z.2)
    (η : Plane) : ContinuousAt (row j) (0,z,η) := by
  have hg := Flight.smooth_of_pos (side j) (offset j) (a := z) hz.x_pos
    (lt_trans (by norm_num) hz.high_pair) η
  exact continuousAt_arc (β := fun _ : Params => Flight.β) (d := fun p => detuning j p.1)
    (h := fun p => freqs j p.1) (z := source j) (t := duration j) 2 continuousAt_const
    ((continuous_freqs j).continuousAt.comp' continuousAt_fst)
    (continuousAt_source j hg)
    ((continuous_detuning j).continuousAt.comp' continuousAt_fst)
    hg.timeSmooth.continuousAt (nominal_entry j hz η)

def boxes (U : ℝ) : Set (Node → Raw) :=
  {z | ∀ i, ‖coords i (z i).1‖ ≤ Certificate.Section.radius ∧ ‖phase (z i).2‖ ≤ U}

theorem boxes_compact (U : ℝ) : IsCompact (boxes U) := by
  apply isCompact_pi_infinite (X := fun _ : Node => Raw) (s := fun i =>
    {z : Raw | ‖coords i z.1‖ ≤ Certificate.Section.radius ∧ ‖phase z.2‖ ≤ U})
  intro i
  let A := closedBall (0 : Plane) Certificate.Section.radius ×ˢ closedBall (0 : Plane) U
  let F := fun p : Raw => (chart i p.1, unphase p.2)
  have hA : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF : Continuous F := by
    have hu : Continuous unphase :=
      Increments.reflectVelocity.continuous.add continuous_const
    exact ((FastFlight.chart_smooth i).continuous.comp continuous_fst).prodMk
      (hu.comp continuous_snd)
  have he : F '' A =
      {z : Raw | ‖coords i z.1‖ ≤ Certificate.Section.radius ∧ ‖phase z.2‖ ≤ U} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [F,A,mem_closedBall] using hx
    · intro h
      refine ⟨(coords i z.1, phase z.2), ?_, ?_⟩
      · simpa [A,mem_closedBall] using h
      · simp [F]
  rw [← he]
  exact hA.image hF

theorem boxes_entry {x : Node → Raw} {U : ℝ} (hx : x ∈ boxes U) (i : Node) :
    Certificate.Section.InBox i true (x i).1.1 (x i).1.2 := by
  have h := chart_inBox (i := i) (hx i).1
  rwa [chart_coords] at h

def wordAt (j : Letter) (ε : ℝ) (x : Node → Raw) (P : Word) : Packet :=
  Packet.word (fun i => row j (ε,x i)) P.nodes

theorem test_word (w : AllRows) (j : Letter) (U : ℝ) (P : Word) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ boxes U, Packet.test (detuning j ε) (wordAt j ε x P) := by
  let K := ({0} : Set ℝ) ×ˢ boxes U
  let A := fun q : ℝ × (Node → Raw) => fun i => row j (q.1, q.2 i)
  let d := fun q : ℝ × (Node → Raw) => detuning j q.1
  have hc : IsCompact K := isCompact_singleton.prod (boxes_compact U)
  obtain ⟨δ,hδ,h⟩ := uniform_test hc w P (other j) d A (by
    rintro ⟨ε,x⟩ ⟨hε,hx⟩
    have he : ε = 0 := hε
    subst ε
    refine ⟨detuning_zero _, (continuous_detuning j).continuousAt.comp continuousAt_fst,
      fun i => (x i).1, (fun i _ => boxes_entry hx i), ?_⟩
    intro i _
    have hp := boxes_entry hx i
    exact ⟨ContinuousAt.comp' (x := ((0 : ℝ),x))
      (f := fun p : ℝ × (Node → Raw) => (p.1,p.2 i)) (g := row j)
      (continuousAt_row j hp (x i).2)
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)).continuousAt,
      row_nominal j hp (x i).2⟩)
  filter_upwards [ball_mem_nhds (0:ℝ) hδ] with ε he x hx
  exact h (0,x) ⟨rfl,hx⟩ (ε,x) (by simpa [Prod.dist_eq, max_lt_iff,hδ] using he)

end Damping.Chain
