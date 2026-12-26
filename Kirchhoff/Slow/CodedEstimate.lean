module

public import Kirchhoff.Slow.PendulumEstimate
public import Kirchhoff.Slow.WordEstimate

@[expose] public section

/-!
# From a section code to the slow block estimates

The elementary index is the physical hit index. A stay of duration t
occupies exactly ⌊t/ε⌋ full words. Its j-th increment samples the same
two-sided coded orbit, even when the stay crosses a block boundary.
-/

noncomputable section

namespace Kirchhoff.Slow.Increments

open Kirchhoff.Itinerary
open Schedule
open Finset Set

variable {Z : Type*} [NormedAddCommGroup Z]
  {B : ℕ → Z × SlowPair → SlowPair}
  {c : ContDiffBump (0 : ℝ)} {T : HitTable}
  {R r γ ε L M R₀ : ℝ} {A : Bool → SlowPair} {W : Bool → Word}
  {σ : ℤ → Word} {a : ℤ → Point} {b : Bool → ℤ → Point}
  {C D : Bool → ℕ → ℝ} {k : ℤ} {q : List Stay}
  {G : Node → Node → Point → Point} {s : Node → Node → ℝ}

/-- Exact conversion from a block's elementary offset to the absolute
index of a word in its code, with no rounding inside the word. -/
theorem coded_chunk {l u : List Stay} {t : Stay}
    (hread : Reads σ W ε (l ++ t :: u) k)
    (hzero : ∀ j y, B j (0, y) = step T σ a k ε j y)
    {i : ℕ} (hi : i < ⌊t.2 / ε⌋₊) :
    Discretize.chunk B (hits W ε l) (W t.1).hits i =
      step T σ a (k + words ε l + i) ε := by
  funext j y
  rw [Discretize.chunk, hzero, step, step, (hread.chunk hi).2]
  push_cast
  ring_nf

/-- Verify the frozen-input tests for an entire list of stays. The only
reference dynamics used here are the two periodic codes and the individual
zero-detuning arc observables on them. -/
theorem checks_of_reads {x : SlowPair}
    (h : ∀ i j, Follows i j → Valid R γ (G i j) (s i j))
    (ha : IsOrbit R (OnPath G (labels σ)) a)
    (hb : ∀ w, IsOrbit R (OnPath G (labels (fun _ => W w))) (b w))
    (hT : ∀ i, Regular (cutTable c T i) (box r R) L)
    (hA : ∀ w, ∀ j < (W w).hits, ∀ y, ‖y‖ ≤ c.rIn →
      reference T (W w) (b w) j (unphase y) = physical (C w j) (D w j) (unphase y))
    (hc : ∀ w, ∑ j ∈ range (W w).hits, C w j = -(A w).1)
    (hd : ∀ w, ∑ j ∈ range (W w).hits, D w j = (A w).1 * (A w).2 ^ 2)
    (hread : Reads σ W ε q k)
    (hzero : ∀ j y, B j (0, y) = step (cutTable c T) σ a k ε j y)
    (he : 0 < ε) (her : ε ≤ r) (hM : budget R L ≤ M)
    (hpos : Positive q) (hx : ‖x‖ ≤ R₀) (hrange : Estimate.endRadius A R₀ q < c.rIn) :
    Estimate.Checks A W γ ε M B 0 q x := by
  have h0 := h 0 0 (by decide)
  have hLM := (le_budget h0.radius.le (hT 0).nonneg).trans hM
  apply Estimate.checks_iff.mpr
  intro l t u hq i hi
  subst q
  rw [Nat.zero_add, coded_chunk hread hzero hi]

  refine ⟨(step_arcBounds hT ha.1 (ε := ε) (by rwa [abs_of_pos he]) _ _ _).mono hLM, ?_⟩
  have ht : 0 ≤ t.2 := (hpos t (by simp)).le
  have htime : (i : ℝ) * ε ∈ Icc 0 t.2 :=
    ⟨by positivity, Discretize.prefix_time he.le (Discretize.rounding ht he).1 hi.le⟩
  have hnear := (Estimate.estimate_range A hpos (l := l) (r := u) rfl hx htime).trans_lt hrange
  have href := reference_sum (hA t.1) (hc t.1) (hd t.1) hnear
  have hrun := finite_window (fun j hj => hread.split.2.head j hj) hi
  exact window_frozen h ha (hb t.1) hrun hT he.le her
    (Discretize.stay_decay h0.rate_nonneg h0.rate_lt.le le_rfl le_rfl) hM href

/-! ## Exact fast perturbations of a marked elementary hit -/

/-- This cutoff acts only on the slow increment. The first input is a
fast deviation in the same frame as the planar orbit. The second input
uses the translated pendulum coordinates. -/
def pairStep (c f : ContDiffBump (0 : ℝ)) (T : HitTable) (i : Node)
    (p : Parameter) (x : Point × SlowPair) :=
  (f x.1.1 * f x.1.2) • cutTable c T i (p.1, p.2 + x.1) x.2

def localStep (c f : ContDiffBump (0 : ℝ)) (T : HitTable) (σ : ℤ → Word)
    (a : ℤ → Point) (ε : ℝ) (i : ℤ) :=
  pairStep c f T (labels σ i) (ε, a i)

variable {f : ContDiffBump (0 : ℝ)} {i : Node} {p : Parameter} {x : Point × SlowPair}

theorem pairStep_fast (c : ContDiffBump (0 : ℝ)) (T : HitTable) (i : Node) (p : Parameter)
    (hx : ‖x.1‖ ≤ f.rIn) :
    pairStep c f T i p x = cutTable c T i (p.1, p.2 + x.1) x.2 := by
  rw [Prod.norm_def, max_le_iff] at hx
  rw [pairStep, f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hx.1),
    f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hx.2), one_mul, one_smul]

theorem localStep_zero (c f : ContDiffBump (0 : ℝ)) (T : HitTable) (σ : ℤ → Word)
    (a : ℤ → Point) (ε : ℝ) (k : ℤ) (j : ℕ) (y : SlowPair) :
    localStep c f T σ a ε (start σ k + j) (0, y) = step (cutTable c T) σ a k ε j y := by
  rw [localStep, pairStep_fast c T _ _ (by simpa using f.rIn_pos.le)]
  simp [step]

theorem pairStep_inner (hx : ‖x.1‖ ≤ f.rIn) (hy : ‖x.2‖ ≤ c.rIn) :
    pairStep c f T i p x = translated (T i (p.1, p.2 + x.1)) x.2 := by
  rw [pairStep_fast c T i p hx, cutTable, clip_inner _ _ _ hy]

open scoped Topology

/-- On the inner rectangles the actual and auxiliary maps agree locally,
giving equality of the physical first variations as well. -/
theorem pairStep_inner_jet (hx : ‖x.1‖ < f.rIn) (hy : ‖x.2‖ < c.rIn) :
    fderiv ℝ (pairStep c f T i p) x =
    fderiv ℝ (fun y : Point × SlowPair => translated (T i (p.1, p.2 + y.1)) y.2) x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hx),
      continuousAt_snd.norm.eventually (gt_mem_nhds hy)] with y ha hb
  exact pairStep_inner ha.le hb.le

/-- To compare tails use an absolute cutoff on the input frame coordinates.
This ensures that translating the same section map to a new origin
preserves equality globally. -/
def centeredStep (c f : ContDiffBump (0 : ℝ)) (T : HitTable) (σ : ℤ → Word)
    (a : ℤ → Point) (ε : ℝ) (n : ℤ) (x : Point × SlowPair) :=
  pairStep c f T (labels σ n) (ε, 0) (x.1 + a n, x.2)

theorem centeredStep_inner {n : ℤ} (hx : ‖x.1 + a n‖ ≤ f.rIn) (hy : ‖x.2‖ ≤ c.rIn) :
    centeredStep c f T σ a ε n x = translated (T (labels σ n) (ε, x.1 + a n)) x.2 := by
  rw [centeredStep, pairStep_inner (x := (x.1 + a n, x.2)) hx hy]
  simp

theorem centeredStep_zero (c : ContDiffBump (0 : ℝ)) (T : HitTable) (σ : ℤ → Word)
    (ha : InBox R a) (hf : R ≤ f.rIn) (ε : ℝ) (k : ℤ) (j : ℕ) (y : SlowPair) :
    centeredStep c f T σ a ε (start σ k + j) (0, y) = step (cutTable c T) σ a k ε j y := by
  rw [centeredStep, pairStep_fast c T _ _ (by simpa using (ha (start σ k + j)).trans hf)]
  simp [step]

end Kirchhoff.Slow.Increments
