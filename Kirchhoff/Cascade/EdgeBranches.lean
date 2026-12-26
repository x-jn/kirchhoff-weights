module

public import Kirchhoff.Cascade.CutTraversal
public import Kirchhoff.Cascade.ReferenceCuts

@[expose] public section

/-!
# Realizing the normalized itinerary from the four physical cut types

A single family of cuts with the prescribed frames and uniform safety
windows yields all the two- and three-mode return maps of every finite
trial table. The restriction to a truncation changes neither the coefficients
nor the choice of physical return time.
-/

noncomputable section

namespace Kirchhoff.Cascade.EdgeTypes

open Modal Modal.Mark TrialArc TrialArc.FromCuts BoundedContinuousFunction Factors
open Trial (Node Step Table Data)
open Gluing (Pair)
open MarkTemplates (Point)

variable {p N : ℕ} [NeZero p] {σ : Type*} {w : ℕ → ℕ}
  {β E a f g D m v r₀ ε α C : ℝ} {b : Values p} {tag : ℕ → σ}
  {c : ∀ k : K p σ, Cut (r k) (t k)}
  {q : K p σ → Bool → Point} {x : ∀ k : K p σ, ℤ →ᵇ Coords (r k)}
  {δ R : ℕ → ℝ} {ρ : ℕ → Label → ℝ}

/-- The clock is evaluated on the input table. It is meaningful for
reference tables with unequal copies of an internal coordinate. -/
def trialClock (β E a f g : ℝ) (b : Values p) (tag : ℕ → σ)
    (c : ∀ k : K p σ, Cut (r k) (t k)) (y : Table N w Pair) (s : Node N w) : ℝ :=
  let k := kind p tag s.1
  (c k).time (Cut.tag (Wiring.time s).val) (Cut.params β E (freq a f g b k),
    ActiveSlots.extract (Trial.profileSlot s (I k) (kind_card p tag s.1)) (y s))

variable {d : Data N w Pair}

/-- All interpolated inputs remain in the local ball, using only the
retained entries of the reference and the active part of the trial bounds. -/
theorem segment_distance_of_ref (hα : 0 ≤ d.α)
    (hδ : ∀ j, 0 ≤ d.δ j) (hu : ∀ j, d.δ j ≤ ε)
    (tag : ℕ → σ)
    (href : ∀ s, Trial.Active.reference I (kind_card p tag) d s =
      x (kind p tag s.1) (Wiring.time s).val)
    (s : Node N w) {y : Table N w Pair} (hy : y ∈ segments d) :
    ‖Trial.Active.input I (kind_card p tag) y s -
      x (kind p tag s.1) (Wiring.time s).val‖ ≤ ε := by
  rw [← href]
  let P := Trial.Active.reference I (kind_card p tag) d s
  let Q := fun z => Trial.Active.input I (kind_card p tag) z s
  obtain ⟨z,hz,hseg⟩ := hy
  have he : ‖Q z - P‖ ≤ d.δ (Trial.gen s) := by
    apply (pi_norm_le_iff_of_nonneg (hδ _)).mpr
    intro j
    exact Residual.active_box_bound hz hα hδ
      (Trial.Active.modeAt_active I (kind_card p tag) s j)
      (Trial.profileSlot_ne_omitted _ _ _)
  have hq : Q y ∈ segment ℝ P (Q z) := by
    obtain ⟨u,v,hu,hv,hsm,rfl⟩ := hseg
    exact ⟨u,v,hu,hv,hsm,rfl⟩
  have hy' : Q y ∈ Metric.closedBall P ε :=
    (convex_closedBall P ε).segment_subset (Metric.mem_closedBall_self ((hδ 0).trans (hu 0)))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact he.trans (hu _))) hq
  exact (dist_eq_norm (Q y) P) ▸ Metric.mem_closedBall.mp hy'

/-- Realize the physical events whenever the reference agrees in all
retained pairs. No equality at the erased mark is required. -/
theorem trial_branches_of_ref (ha : 0 < a) (hα : 0 ≤ d.α)
    (hδ : ∀ j, 0 ≤ d.δ j) (hu : ∀ j, d.δ j ≤ ε)
    (hframe : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hw : ∀ k, (c k).Windows ((β,E),freq a f g b k) (x k) D m v r₀ ε)
    (tag : ℕ → σ)
    (href : ∀ s, Trial.Active.reference I (kind_card p tag) d s =
      x (kind p tag s.1) (Wiring.time s).val)
    (hmargin : ∀ s, 2*m^2 ≤ Mark.margin β E 0 0 (Trial.activeMark s)
      (fun i => d.ref s i.val)) :
    ∃ B : Branches N w, B.Valid β E a f g D m v r₀ b d ∧
      B.ValidSegment β E a f g D m r₀ b d ∧
      ∀ s t, Step s t → ∀ y, B.time β E a f g b y s = trialClock β E a f g b tag c y s := by
  apply assemble (clock := trialClock β E a f g b tag c) hmargin
  intro s t hst
  let k := kind p tag s.1
  have he : data a f g b k = edgeData a f g b (Trial.edge s) :=
    data_index ha f g b tag (Trial.edge s)
  rw [← he]
  exact atEdge_of_windows (e := data a f g b k) (x := x k) hst (kind_card p tag s.1)
    (hframe k) (hw k) ((hδ 0).trans (hu 0)) fun _ hy =>
      segment_distance_of_ref hα hδ hu tag href s hy

/-- The common segment gate applies also when interpolation precedes
extraction of the retained pairs. -/
theorem trial_segment_distance (hα : 0 ≤ α) (hδ : ∀ j, 0 ≤ δ j) (hu : ∀ j, δ j ≤ ε)
    (s : Node N w) {y : Table N w Pair}
    (hy : y ∈ segments (trialData N w tag q x δ α R C ρ)) :
    ‖Trial.Active.input I (kind_card p tag) y s -
      x (kind p tag s.1) (Wiring.time s).val‖ ≤ ε := by
  exact segment_distance_of_ref (d := trialData N w tag q x δ α R C ρ)
    hα hδ hu tag trial_reference s hy

/-- Realize the physical events in both ambient dimensions, keeping
the branch clock on every interpolated input and every reference. -/
theorem trial_branches (ha : 0 < a) (hα : 0 ≤ α) (hδ : ∀ j, 0 ≤ δ j)
    (hu : ∀ j, δ j ≤ ε) (hframe : ∀ k, (c k).frame = CutFrame.frame (phase k))
    (hw : ∀ k, (c k).Windows ((β,E),freq a f g b k) (x k) D m v r₀ ε)
    (N : ℕ) (w : ℕ → ℕ) (tag : ℕ → σ) (q : K p σ → Bool → Point)
    (R : ℕ → ℝ) (C : ℝ) (ρ : ℕ → Label → ℝ) :
    let d := trialData N w tag q x δ α R C ρ
    ∃ B : Branches N w, B.Valid β E a f g D m v r₀ b d ∧
      B.ValidSegment β E a f g D m r₀ b d ∧
      ∀ s t, Step s t → ∀ y, B.time β E a f g b y s = trialClock β E a f g b tag c y s := by
  intro d
  exact trial_branches_of_ref (d := d) ha hα hδ hu hframe hw tag
    trial_reference (trial_margin hframe ((hδ 0).trans (hu 0)) hw)

end Kirchhoff.Cascade.EdgeTypes
