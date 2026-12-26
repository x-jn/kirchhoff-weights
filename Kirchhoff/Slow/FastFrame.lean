module

public import Kirchhoff.Certificate.Symbolic
public import Kirchhoff.Slow.FastRemainder
public import Kirchhoff.Slow.WordEstimate
public import Kirchhoff.Slow.Tail
public import Kirchhoff.Slow.Coordinates
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section

/-!
# Fast section maps in source and target frames

All planar references lie in a common closed coordinate ball. Its
enlargement lies in the domain of the physical return and avoids the
zero pair. Source charts and target inverse charts are affine and
independent of the detuning, so the first-variation cancellation is
preserved. Recentering each hit gives one common table of absolute
maps, including outside the inner slow cutoff.
-/

noncomputable section

namespace Kirchhoff.Slow.FastFlight

open Metric Filter Set
open scoped Topology ContDiff
open Itinerary Certificate.Symbolic Increments FastRemainder

abbrev Label := Node × Node
abbrev Pair := SlowPair

/-- The exact planar map written in the two frames of a directed edge. -/
def H (ij : Label) : Pair → Pair :=
  edge Certificate.Physical.returnMap ij.1 ij.2

theorem chart_smooth (i : Node) : ContDiff ℝ ∞ (chart i) :=
  contDiff_const.add (frame i).contDiff

theorem coords_smooth (i : Node) : ContDiff ℝ ∞ (coords i) :=
  (frame i).symm.contDiff.comp (contDiff_id.sub contDiff_const)

set_option maxRecDepth 4096 in
/-- The compact coordinate ball may be enlarged uniformly, without
choosing an itinerary or a detuning. -/
theorem enlargement :
    ∃ R > Certificate.Section.radius, ∀ i : Node, ∀ w : Pair, ‖w‖ ≤ R →
      chart i w ∈ Certificate.Physical.domain ∧ 0 < Coordinates.sq (chart i w) := by
  let S := Certificate.Physical.domain ∩ {p | 0 < Coordinates.sq p}
  have hS : IsOpen S := Certificate.Physical.domain_open.inter
    (isOpen_lt continuous_const Coordinates.contDiff_sq.continuous)
  let U := ⋂ i : Node, chart i ⁻¹' S
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    hS.preimage (chart_smooth i).continuous
  have hsub : closedBall (0 : Pair) Certificate.Section.radius ⊆ U := by
    intro w hw
    refine mem_iInter.mpr fun i => ?_
    have hb := chart_inBox (i := i) (z := w) (by simpa [mem_closedBall] using hw)
    exact ⟨hb.x_pos, lt_trans (by norm_num : (0 : ℝ) < (1 / 10) ^ 2) hb.high_pair⟩
  obtain ⟨r, hr, ht⟩ :=
    (isCompact_closedBall _ _).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall hr.le Certificate.Section.radius_pos.le] at ht
  refine ⟨r + Certificate.Section.radius, lt_add_of_pos_left _ hr, fun i w hw => ?_⟩
  exact mem_iInter.mp (ht (show w ∈ closedBall (0 : Pair) (r + Certificate.Section.radius)
    by simpa [mem_closedBall] using hw)) i

theorem H_smooth (ij : Label) {a : Pair} (ha : chart ij.1 a ∈ Certificate.Physical.domain) :
    ContDiffAt ℝ ∞ (H ij) a :=
  (coords_smooth ij.2).contDiffAt.comp a
    ((Certificate.Physical.returnMap_smooth_of_mem ij.1 ha).comp a
      (chart_smooth ij.1).contDiffAt)

/-- Pull a physical fast return back to the hit frames and the real
pendulum phase coordinate. -/
def framed (F : Node → Datum → Pair) (ij : Label) (p : Datum) : Pair :=
  coords ij.2 (F ij.1 (p.1, chart ij.1 p.2.1, unphase p.2.2))

theorem framed_smooth {F : Node → Datum → Pair} {ij : Label} {a η : Pair}
    (hs : ContDiffAt ℝ ∞ (F ij.1) (0, chart ij.1 a, unphase η)) :
    ContDiffAt ℝ ∞ (framed F ij) (0, a, η) := by
  have hu : ContDiff ℝ ∞ unphase := reflectVelocity.contDiff.add contDiff_const
  have hp : ContDiff ℝ ∞ (fun p : Datum => (p.1, chart ij.1 p.2.1, unphase p.2.2)) :=
    contDiff_fst.prodMk (((chart_smooth ij.1).comp contDiff_snd.fst).prodMk
      (hu.comp contDiff_snd.snd))
  exact (coords_smooth ij.2).contDiffAt.comp (0, a, η)
    (hs.comp (0, a, η) (f := fun p : Datum => (p.1, chart ij.1 p.2.1, unphase p.2.2))
      hp.contDiffAt)

theorem framed_first {F : Node → Datum → Pair} {ij : Label} {a η : Pair}
    (hd : HasDerivAt (fun t => F ij.1 (t, chart ij.1 a, unphase η)) 0 0) :
    HasDerivAt (fun t => framed F ij (t, a, η)) 0 0 := by
  have h := (coords_derivative ij.2 _).comp_hasDerivAt 0 hd
  rw [map_zero] at h
  exact h

set_option maxRecDepth 4096 in
/-- Sufficient physical identities on the open domain of the section. -/
theorem eligible_of (c : ContDiffBump (0 : ℝ)) {F : Node → Datum → Pair}
    (hs : ∀ i a, a ∈ Certificate.Physical.domain → 0 < Coordinates.sq a →
      ∀ η, ContDiffAt ℝ ∞ (F i) (0, a, η))
    (hn : ∀ i a, a ∈ Certificate.Physical.domain → 0 < Coordinates.sq a →
      ∀ η, F i (0, a, η) = Certificate.Physical.returnMap i a)
    (hd : ∀ i a, a ∈ Certificate.Physical.domain → 0 < Coordinates.sq a →
      ∀ η, HasDerivAt (fun t => F i (t, a, η)) 0 0) :
    ∃ R > Certificate.Section.radius, ∀ ij, Return c (framed F ij) (H ij) R := by
  obtain ⟨R, hR, h⟩ := enlargement
  refine ⟨R, hR, fun ij => ?_⟩
  constructor
  · intro a ha
    exact (H_smooth ij (h ij.1 a ha).1).of_le (by simp)
  · intro a ha η _
    obtain ⟨hp, hq⟩ := h ij.1 a ha
    exact (framed_smooth (ij := ij) (F := F) (hs ij.1 _ hp hq (unphase η))).of_le (by simp)
  · intro a ha η _
    obtain ⟨hp, hq⟩ := h ij.1 a ha
    exact congrArg (coords ij.2) (hn ij.1 _ hp hq (unphase η))
  · intro a ha η _
    obtain ⟨hp, hq⟩ := h ij.1 a ha
    exact framed_first (hd ij.1 _ hp hq (unphase η))

/-- Global fast formula after clipping the detuning correction. -/
def absolute (c : ContDiffBump (0 : ℝ)) (T : Label → Datum → Pair)
    (ε : ℝ) (ij : Label) (a η : Pair) : Pair :=
  H ij a + correction c (T ij) (H ij) (ε, a, η)

/-- A single absolute table for both components of the map. -/
def full (c : ContDiffBump (0 : ℝ)) (T : Label → Datum → Pair)
    (ε : ℝ) (B : Node → Pair × Pair → Pair) (ij : Label) (p : Pair × Pair) :
    Pair × Pair :=
  (absolute c T ε ij p.1 p.2, p.2 + ε • B ij.1 p)

theorem absolute_inner {c : ContDiffBump (0 : ℝ)} (T : Label → Datum → Pair)
    (ε : ℝ) (ij : Label) (a : Pair) {η : Pair} (hη : ‖η‖ ≤ c.rIn) :
    absolute c T ε ij a η = T ij (ε, a, η) := by
  rw [absolute, correction, clip_inner _ _ _ hη]
  dsimp only
  abel

theorem absolute_centered (c : ContDiffBump (0 : ℝ)) (T : Label → Datum → Pair)
    (ε : ℝ) (ij : Label) (a z η : Pair) :
    fderiv ℝ (H ij) a z + FastRemainder.Q c (T ij) (H ij) ε a z η + H ij a =
      absolute c T ε ij (a + z) η := by
  rw [absolute, FastRemainder.Q]
  abel



/-- Any two-sided sequence of labels can be used. At a switch the target
frame is the one at the next hit, including on the last edge of a word. -/
def edges (p : ℤ → Node) (i : ℤ) : Label := (p i, p (i+1))

theorem centered_of {S : Matching.System Pair Pair} {c : ContDiffBump (0 : ℝ)}
    {T : Label → Datum → Pair} {B : Node → Pair × Pair → Pair}
    {ε : ℝ} {p : ℤ → Node} {a : ℤ → Pair}
    (ha : ∀ i, a (i+1) = H (edges p i) (a i))
    (hA : ∀ i, S.A i = fderiv ℝ (H (edges p i)) (a i))
    (hQ : ∀ i, S.Q i = FastRemainder.Q c (T (edges p i)) (H (edges p i)) ε (a i))
    (hB : ∀ i w, S.B i w = B (p i) (a i + w.1, w.2)) :
    Matching.System.Centered S ε a (edges p) (full c T ε B) := by
  rintro i ⟨z, η⟩
  apply Prod.ext
  · change S.A i z + S.Q i z η + a (i+1) = absolute c T ε (edges p i) (z + a i) (η + 0)
    rw [ha i, hA, hQ, add_zero, add_comm z]
    exact absolute_centered c T ε (edges p i) (a i) z η
  · change η + ε • S.B i (z, η) + 0 = η + 0 + ε • B (p i) (z + a i, η + 0)
    rw [hB, add_zero, add_zero, add_comm z]

end Kirchhoff.Slow.FastFlight
