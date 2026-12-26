module

public import Kirchhoff.Slow.JointBounds
public import Kirchhoff.Slow.FlightSmooth
public import Kirchhoff.Slow.FastFrame
public import Kirchhoff.Slow.WordSolvers

@[expose] public section

/-!
# Slow increments on the actual lifted flights

The same first-hit flight produces both the fast and the slow return.
At zero detuning the reference word is an exact sum of the certified
C and D integrals, with one common factor of ε for the whole word.
-/

noncomputable section

namespace Kirchhoff.Slow.ArcWord

open Kirchhoff.Itinerary Kirchhoff.Cascade
open Certificate.Symbolic WordSolvers Increments
open scoped ContDiff Topology

/-- Select the two-plane rotation corresponding to a letter of the cascade. -/
def side : Letter → Section.Side
  | .F => .low
  | .G => .high

theorem index_side (j : Letter) : PlanarArc.index (side j) = WordSolvers.index j := by
  cases j <;> rfl

/-- Slow increment of the same physical hit that defines the fast return.
The frame change acts solely on the section coordinates. -/
def table (s : Section.Side) (δ : ℝ) : HitTable :=
  fun i p η => Flight.increment s δ (p.1, chart i p.2, η)

variable {s : Section.Side} {δ ε : ℝ} {i : Node} {w η y : SlowPair}

/-- Exact slow update in the original angle and angular momentum. -/
theorem update (hf : Flight.Exists s δ (ε, chart i w, η)) :
    (Flight.terminal s δ (ε, chart i w, η)).1.2 =
      η + ε • table s δ i (ε, w) η :=
  hf.update

/-- Exact slow update in the pendulum coordinates. -/
theorem translated_update (hf : Flight.Exists s δ (ε, chart i w, unphase y)) :
    phase (Flight.terminal s δ (ε, chart i w, unphase y)).1.2 =
      y + ε • translated (table s δ i (ε, w)) y := by
  rw [update hf, phase_step, phase_unphase]

theorem centered_update {c f : ContDiffBump (0 : ℝ)} {σ : ℤ → Word} {a : ℤ → Point}
    {n : ℤ} {x : Point × SlowPair} (hx : ‖x.1 + a n‖ ≤ f.rIn) (hy : ‖x.2‖ ≤ c.rIn)
    (hf : Flight.Exists s δ (ε, chart (labels σ n) (x.1 + a n), unphase x.2)) :
    phase (Flight.terminal s δ (ε, chart (labels σ n) (x.1 + a n), unphase x.2)).1.2 =
      x.2 + ε • centeredStep c f (table s δ) σ a ε n x := by
  rw [centeredStep_inner hx hy, translated_update hf]

variable (h : AllRows) (j : Letter) (P : Word) (δ : ℝ)

/-- The canonical first-return integrals at all periodic hit phases. -/
theorem reference :
    ∀ n < P.hits, ∀ x, Increments.reference (table (side j) δ) P
      (frameOrbit h (fun _ => P)) n x =
        physical (arcC h j (Certificate.Physical.cycleNode P n))
          (arcD h j (Certificate.Physical.cycleNode P n)) x := by
  intro n hn x
  rw [Increments.reference, table, ← periodic_point h P hn]
  rw [Flight.increment_zero (side j) δ (h.joined_inBox _), index_side]
  rfl


theorem vector_field (x : SlowPair) :
    (∑ n ∈ Finset.range P.hits, translated (Increments.reference (table (side j) δ) P
      (frameOrbit h (fun _ => P)) n) x) = Pendulum.field (rate h j P) (amplitude h j P) x := by
  apply Eq.trans _ (word_field h j P x)
  apply Finset.sum_congr rfl
  intro n hn
  rw [show Increments.reference (table (side j) δ) P (frameOrbit h (fun _ => P)) n = _
    from funext (reference h j P δ n (Finset.mem_range.mp hn))]

theorem smooth_chart {i : Node} {a η : Point} {s : Section.Side} {δ : ℝ}
    (hd : ContDiffAt ℝ ∞ (Flight.increment s δ) (0, chart i a, η)) :
    ContDiffAt ℝ 2 (Function.uncurry (table s δ i)) ((0, a), η) := by
  let J := fun p : Parameter × SlowPair => (p.1.1, chart i p.1.2, p.2)
  have hJ : ContDiff ℝ ∞ J :=
    contDiff_fst.fst.prodMk (((FastFlight.chart_smooth i).comp
      contDiff_fst.snd).prodMk contDiff_snd)
  exact (hd.comp ((0, a), η) (f := J) hJ.contDiffAt).of_le (by norm_num)

open Filter

set_option maxRecDepth 4096 in
/-- The affine pullback of the actual first return is smooth throughout
the enlarged frame boxes, with arbitrary initial angle and momentum. -/
theorem smooth {R : ℝ} (s : Section.Side) (δ : ℝ)
    (hr : ∀ i : Node, ∀ w : Point, ‖w‖ ≤ R →
      chart i w ∈ Certificate.Physical.domain ∧ 0 < Coordinates.sq (chart i w))
    (c : ContDiffBump (0 : ℝ)) :
    ∀ i, ∀ a : Point, ‖a‖ ≤ R → ∀ y : Point, ‖y‖ ≤ c.rOut →
      ContDiffAt ℝ 2 (Function.uncurry (table s δ i)) ((0, a), unphase y) := by
  intro i a ha y _
  obtain ⟨hz, hq⟩ := hr i a ha
  exact smooth_chart (Flight.increment_smooth_of_pos s δ hz hq _)

set_option maxRecDepth 4096 in
/-- One iterate of the slow recurrence evaluated on the coded planar
orbit. The bound is uniform over both words, all itineraries, all
positions, all run lengths and the entire prescribed bounded set. -/
theorem word_estimate {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ σ : ℤ → Word, ∀ k : ℤ, ∀ P : Word, ∀ d : ℕ,
      (∀ t : ℤ, k - d ≤ t → t ≤ k + d → σ t = P) → ∀ x : SlowPair, ‖x‖ ≤ B →
        let W := trueWord (table (side j) δ) σ (frameOrbit h σ) k ε P.hits
        let V := Pendulum.field (rate h j P) (amplitude h j P)
        DifferentiableAt ℝ W x ∧
        ‖W x - (x + ε • V x)‖ ≤ C * (ε ^ 2 + ε * Certificate.Table.rate ^ d) ∧
        ‖fderiv ℝ W x - (ContinuousLinearMap.id ℝ SlowPair + ε • fderiv ℝ V x)‖ ≤
          C * (ε ^ 2 + ε * Certificate.Table.rate ^ d) := by
  let c : ContDiffBump (0 : ℝ) := ⟨B + 1, B + 2, by positivity, by linarith⟩
  have hr : ∀ i : Node, ∀ w : Point, ‖w‖ ≤ Certificate.Section.radius →
      chart i w ∈ Certificate.Physical.domain ∧ 0 < Coordinates.sq (chart i w) := by
    obtain ⟨R, hR, h⟩ := FastFlight.enlargement
    exact fun i w hw => h i w (hw.trans hR.le)
  obtain ⟨r, hr, L, hL, ht⟩ := uniform_cutTable (smooth (side j) δ hr c)
  let M := budget Certificate.Section.radius L
  have hM : 0 ≤ M := hL.trans (le_budget Certificate.Section.radius_pos.le hL)
  have hs : ∀ᶠ ε : ℝ in 𝓝 0, 180 * ε * M < 1 :=
    (show ContinuousAt (fun ε : ℝ => 180 * ε * M) 0 by fun_prop).eventually
      (gt_mem_nhds (by simp))
  refine ⟨cost M, cost_nonneg hM, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds] with ε hε her hh
  intro σ k P d hrun x hx
  apply coded_word_error (C := fun n => arcC h j (Certificate.Physical.cycleNode P n))
    (D := fun n => arcD h j (Certificate.Physical.cycleNode P n))
    (valid h.raw_bounds) (frameOrbit_spec h σ) (frameOrbit_spec h (fun _ => P)) hrun ht
    (fun n hn y _ => reference h j P δ n hn (unphase y))
    (word_sums h j P).1 (word_sums h j P).2
    (show 0 < ε from hε).le (show ε < r from her).le (M := M) le_rfl hh.le
  change ‖x‖ + ε * (90 * M) < B + 1
  linarith

end Kirchhoff.Slow.ArcWord
