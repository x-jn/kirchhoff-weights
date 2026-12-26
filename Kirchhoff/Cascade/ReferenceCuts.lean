module

public import Kirchhoff.Cascade.ReferenceSections
public import Kirchhoff.Cascade.CutPeriods

@[expose] public section

/-!
# Concrete reference tables for the four-edge schedule

The table uses the restricted periodic index and the chosen signed
type. Marked points are included with zero external oscillators.
Consecutive limiting sections agree in the shared coordinates, while
the two samples at a finite middle are controlled by the same
exponential estimate.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark BoundedContinuousFunction
open MarkTemplates (Point)
open Trial (Data Node Mode)
open Gluing (Pair)

variable {p : ℕ} [NeZero p] {σ : Type*}
    {N : ℕ} {w : ℕ → ℕ} {tag : ℕ → σ}
    {b : ∀ k : K p σ, Cut (r k) (t k)}
    {q : K p σ → Bool → Point}
    {x : ∀ k : K p σ, ℤ →ᵇ Coords (r k)}
    {ν C D : K p σ → ℝ} {β E μ B : ℝ}
    {H : ∀ k : K p σ, Axis k → ℝ}
    {δ R : ℕ → ℝ} {α c : ℝ} {ρ : ℕ → Label → ℝ}

/-- The two limiting profiles in the common section order. -/
def markSide (q : K p σ → Bool → Point) (d : Bool) (k : K p σ) : Coords (r k) :=
  included k (q k d)

/-- A single marked pair for each mark in a finite truncation. -/
def trialMarks (N : ℕ) (tag : ℕ → σ) (q : K p σ → Bool → Point) : ℕ → Pair :=
  Trial.Reference.shared I (markSide q false) (markSide q true) (kind (N := N) p tag)


/-- Concrete inputs to the fixed point problem. The generation scales
and the slow-difference constant are supplied after the ideal choices. -/
def trialData (N : ℕ) (w : ℕ → ℕ) (tag : ℕ → σ) (q : K p σ → Bool → Point)
    (x : ∀ k : K p σ, ℤ →ᵇ Coords (r k)) (δ : ℕ → ℝ) (α : ℝ)
    (R : ℕ → ℝ) (c : ℝ) (ρ : ℕ → Label → ℝ) : Data N w Pair :=
  Trial.Reference.data I (kind_card p tag) (fun k n => x k n) (trialMarks N tag q)
    w δ α R c ρ

omit [NeZero p] in
theorem marks_supported (q : K p σ → Bool → Point) (d : Bool) :
    Trial.Reference.Supported I (markSide q d) :=
  fun k _ h => included_external (q k d) h

theorem marks_joined
    (hj : ∀ m, q (atIndex p tag m) true = q (atIndex p tag (m+1)) false) :
    Trial.Reference.Joined I (markSide q false) (markSide q true) (kind (N := N) p tag) := by
  intro e f hef
  rw [markSide, markSide, included_internal, included_internal]
  change (q (atIndex p tag e.val) true).2 free = (q (atIndex p tag f.val) false).2 free
  rw [hef, hj]


theorem trial_reference (s : Node N w) :
    Trial.Active.reference I (kind_card p tag) (trialData N w tag q x δ α R c ρ) s =
      x (kind p tag s.1) (Wiring.time s).val :=
  Trial.Reference.reference_eq I (kind_card p tag) s

theorem trial_distance {y : Trial.Table N w Pair}
    (hy : y ∈ (trialData N w tag q x δ α R c ρ).box) (hα : 0 ≤ α)
    (hδ : ∀ j, 0 ≤ δ j) (s : Node N w) :
    ‖Trial.Active.input I (kind_card p tag) y s -
      x (kind p tag s.1) (Wiring.time s).val‖ ≤ δ (Trial.gen s) :=
  Trial.Reference.dist I (kind_card p tag) (fun k j => x k j) (trialMarks _ tag q)
    hy hα hδ s

variable (hcut : ∀ k, (b k).Continued (ν k) (C k) (D k) ((β,E),H k) (x k)
    (included k (q k false)) (included k (q k true)))

include hcut in
theorem trial_along :
    Trial.Active.Along I (kind_card p tag) (trialData N w tag q x δ α R c ρ)
      (fun k => (b k).F ((β,E),H k))
      (fun k => (b k).A ((β,E),H k) (x k)) :=
  Trial.Reference.cut_along I (kind_card p tag) (fun k => (hcut k).toOrbit)


include hcut in
omit [NeZero p] in
theorem trial_converges (hμ : ∀ k, μ ≤ ν k) (hB : ∀ k, C k ≤ B) :
    Trial.Reference.Converges (fun k n => x k n) (markSide q false) (markSide q true) μ B := by
  intro k i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB k) (Real.exp_pos _).le)
  split
  · next hi => exact (hcut k).geometric.left_profile_bound (hμ k) hi
  · next hi => exact (hcut k).geometric.right_profile_bound (hμ k) (lt_of_not_ge hi)

include hcut in
theorem trial_tails (hμ : ∀ k, μ ≤ ν k) (hB : ∀ k, C k ≤ B) :
    Trial.Active.TailDecay I (kind_card p tag) (trialData N w tag q x δ α R c ρ) μ B :=
  Trial.Reference.tails I (kind_card p tag) (marks_supported q false) (marks_supported q true)
    (trial_converges hcut hμ hB)

include hcut in
theorem trial_decay (hμ : ∀ k, μ ≤ ν k) (hB : ∀ k, C k ≤ B)
    (hj : ∀ m, q (atIndex p tag m) true = q (atIndex p tag (m+1)) false) :
    Residual.ReferenceDecay (trialData N w tag q x δ α R c ρ) μ B :=
  Trial.Reference.decay (kind_card p tag) (marks_joined hj)
    (marks_supported q false) (marks_supported q true) (trial_converges hcut hμ hB)


variable {T m v a ε : ℝ}

theorem trial_margin (hframe : ∀ k, (b k).frame = CutFrame.frame (phase k))
    (hε : 0 ≤ ε) (hw : ∀ k, (b k).Windows ((β,E),H k) (x k) T m v a ε) (s : Node N w) :
    2*m^2 ≤ Mark.margin β E 0 0 (Trial.activeMark s)
      (fun i => (trialData N w tag q x δ α R c ρ).ref s i.val) :=
  Trial.Reference.table_margin I (kind_card p tag) (fun k => axes k true)
    (b := b) hframe hε hw s

theorem trial_safe_distance {y : Trial.Table N w Pair}
    (hy : y ∈ (trialData N w tag q x δ α R c ρ).box) (hα : 0 ≤ α)
    (hδ : ∀ j, 0 ≤ δ j) (hu : ∀ j, δ j ≤ ε)
    (s : Node N w) (z : Coords (r (kind p tag s.1)))
    (hz : z ∈ segment ℝ (x (kind p tag s.1) (Wiring.time s).val)
      (Trial.Active.input I (kind_card p tag) y s)) :
    ‖z - x (kind p tag s.1) (Wiring.time s).val‖ ≤ ε := by
  let P := x (kind p tag s.1) (Wiring.time s).val
  have htrial : Trial.Active.input I (kind_card p tag) y s ∈ Metric.closedBall P ε := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (trial_distance hy hα hδ s).trans (hu _)
  have hz' : z ∈ Metric.closedBall P ε :=
    (convex_closedBall P ε).segment_subset (Metric.mem_closedBall_self ((hδ 0).trans (hu 0)))
      htrial hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz'
  exact hz'
end Kirchhoff.Cascade.EdgeTypes
