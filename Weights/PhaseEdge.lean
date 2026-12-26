module

public import Weights.PhaseClock
public import Weights.PhaseMatrix

@[expose] public section

/-!
# One edge of the actual clock

An outgoing proposal changes both cut indices. Estimates for the
new tests use exactly n outgoing returns followed by the flight.
Only trials through the incoming cut enter the fresh test scores.
The subsequent correction of old and new scores uses the full row
of node weights on the enlarged interval.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Products Cascade.Directions Cascade.BandLimit Finset

variable {K M a : ℕ} {i : Label} {E : Label → ℕ → Prop}
  {S₀ H : ℕ → ℝ} {e : ℕ → ℕ} {d δ c η σ level : ℝ}
  {α : Label → ℕ → Plane} {β : Label → ℕ → Row}
  {old : Label → ℕ → Op} {T : ℕ → Label → ℕ → Op}
  {S : Finset Op} {scores : Finset ℝ}

def schedule (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (M n : ℕ) :=
  propose e M (minimum S₀ H M) n

def window (S₀ H : ℕ → ℝ) (K M : ℕ) :=
  Icc (minimum S₀ H M) (minimum S₀ H M + width K)

def pathScore (S₀ H : ℕ → ℝ) (e : ℕ → ℕ)
    (α : Label → ℕ → Plane) (β : Label → ℕ → Row) (T : Label → ℕ → Op) : Score :=
  cutScore α β (outCut S₀ H e) (inCut S₀ H e) T

def proposedScore (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (M : ℕ)
    (α : Label → ℕ → Plane) (β : Label → ℕ → Row) (T : ℕ → Label → ℕ → Op) (n : ℕ) :=
  pathScore S₀ H (schedule S₀ H e M n) α β (T n)

theorem out_lt_middle (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (ha : a < M) :
    outCut S₀ H e a < middle S₀ H e M :=
  (out_lt_next ..).trans_le ((middle_strict S₀ H e).monotone ha)

/-- Old scores follow just from equality of transfers before the middle. -/
theorem old_scores
    (hpre : ∀ n ∈ window S₀ H K M, ∀ i s, s < middle S₀ H e M → T n i s = old i s) :
    ∀ n ∈ window S₀ H K M, ∀ i a b, MarkTest K E i a b → b ≤ M →
      proposedScore S₀ H e M α β T n i a b = pathScore S₀ H e α β old i a b := by
  intro n hn
  have he := propose_before e M (minimum S₀ H M) n
  refine cutScore_prefix (fun _ ha => out_agree he ha) (fun _ hb => in_agree he hb) ?_
  intro i a b _ hb s _ hs
  exact hpre n hn i s
    (hs.trans_le ((in_le_middle ..).trans ((middle_strict S₀ H e).monotone hb)))

/-- Approximation on the adjacent flight, with its trial-dependent index. -/
def FlightApprox (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (α : Label → ℕ → Plane) (β : Label → ℕ → Row) (T : ℕ → Label → ℕ → Op)
    (scores : Finset ℝ) (η : ℝ) (i : Label) : Prop :=
  ∃ (U : Op) (ε : ℝ), β i (M+1) (U (α i M)) ∈ scores ∧
    ‖β i (M+1)‖ * (ε * ‖α i M‖) ≤ η ∧
    ∀ n ∈ window S₀ H K M, ‖U - T n i (middle S₀ H e M + n)‖ ≤ ε

/-- Approximation on the varying outgoing half and its flight. The
pre-existing prefix N and the entire sequence θ are fixed across trials. -/
def HalfApprox (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ)
    (α : Label → ℕ → Plane) (β : Label → ℕ → Row)
    (old : Label → ℕ → Op) (T : ℕ → Label → ℕ → Op)
    (S : Finset Op) (d δ σ η : ℝ) (i : Label) (a : ℕ) : Prop :=
  let N := travel (old i) (outCut S₀ H e a) (middle S₀ H e M)
  let A := minimum S₀ H M
  d ≤ ‖β i (M+1)‖ ∧ d ≤ ‖α i a‖ ∧ Lower δ N ∧
    ∃ U ∈ S, ∃ (B : Op) (θ : ℕ → ℝ) (ε : ℝ), Lower δ B ∧
      ‖β i (M+1)‖ * (ε * ‖N (α i a)‖) ≤ η ∧
      (∀ r, A ≤ r → r < A+width K → |θ r - Elliptic.angle U| ≤ tolerance (width K) σ) ∧
      ∀ n ∈ window S₀ H K M,
        ‖B * Elliptic.turn (Elliptic.J U) (accumulated θ n) -
          segment (T n i) (middle S₀ H e M) (n+1)‖ ≤ ε

theorem FlightApprox.flight (h : FlightApprox S₀ H e K M α β T scores η i)
    (hf : ∀ x ∈ scores, 4*η ≤ |x|) :
    Flight (width K) (minimum S₀ H M) η
      (fun n => proposedScore S₀ H e M α β T n i M (M+1)) := by
  obtain ⟨U,ε,hU,hε,hprod⟩ := h
  refine flight_of_transfer (P := fun n => T n i (middle S₀ H e M + n))
    (hf _ hU) hprod hε ?_
  intro n hn
  rw [proposedScore, pathScore, cutScore_flight (inCut_next ..), schedule,
    propose_cut e (mem_Icc.mp hn).1]

theorem HalfApprox.moving (h : HalfApprox S₀ H e K M α β old T S d δ σ η i a)
    (ha : a < M)
    (hpre : ∀ n ∈ window S₀ H K M, ∀ i s, s < middle S₀ H e M → T n i s = old i s)
    (hamp : ∀ U ∈ S, ∀ B N : Op, Lower δ B → Lower δ N →
      ∀ (y : Row) (x : Plane), d ≤ ‖y‖ → d ≤ ‖x‖ →
        c ≤ ‖Elliptic.amp (Elliptic.J U) (y ∘L B) (N x)‖) :
    Moving (width K) (minimum S₀ H M) (anglesOf S) σ c η
      (fun n => proposedScore S₀ H e M α β T n i a (M+1)) := by
  obtain ⟨hβ,hα,hN,U,hU,B,θ,ε,hB,hε,hang,hprod⟩ := h
  refine moving_of_cut
    (first := fun n => outCut S₀ H (schedule S₀ H e M n))
    (last := fun n => inCut S₀ H (schedule S₀ H e M n))
    (prior := old i) (T := T) (x := α) (y := β) (M := M) (i := i) (a := a)
    hU ?_ (out_lt_middle S₀ H e ha).le ?_ ?_ (hamp _ hU _ _ hB hN _ _ hβ hα)
    hang ?_ hε
  · exact fun n _ => out_agree (propose_before e M (minimum S₀ H M) n) ha
  · intro n hn
    rw [inCut_next, schedule, propose_cut e (mem_Icc.mp hn).1]
    omega
  · exact fun n hn s _ hs => hpre n hn i s hs
  · intro n hn
    rw [inCut_next, schedule, propose_cut e (mem_Icc.mp hn).1, travel,
      show middle S₀ H e M + n + 1 - middle S₀ H e M = n+1 by omega]
    exact hprod n hn

/-- The count and both test margins before and after the trial correction.
The hypotheses on the finite lists are supplied by operator_margins. -/
theorem choose_edge
    (hσ : 0 < σ) (sep : Separated (width K) (anglesOf S) σ)
    (hc : 0 < c) (hη : 4*η ≤ c*(σ/2)) (hf : ∀ x ∈ scores, 4*η ≤ |x|)
    (hamp : ∀ U ∈ S, ∀ B N : Op, Lower δ B → Lower δ N →
      ∀ (y : Row) (x : Plane), d ≤ ‖y‖ → d ≤ ‖x‖ →
        c ≤ ‖Elliptic.amp (Elliptic.J U) (y ∘L B) (N x)‖)
    (he : ∀ j, e j ≤ width K) (hlevel : level ≤ 3*η)
    (prior : Pass K E M (pathScore S₀ H e α β old) level)
    (hpre : ∀ n ∈ window S₀ H K M, ∀ i s, s < middle S₀ H e M → T n i s = old i s)
    (flight : ∀ i, M ∈ bands K i → E i M → E i (M+1) →
      FlightApprox S₀ H e K M α β T scores η i)
    (half : ∀ i a, MarkTest K E i a (M+1) → a < M →
      HalfApprox S₀ H e K M α β old T S d δ σ η i a) :
    ∃ n ∈ window S₀ H K M, (∀ j, schedule S₀ H e M n j ≤ width K) ∧
      (∀ j < M, schedule S₀ H e M n j = e j) ∧
      NewPass K E M (proposedScore S₀ H e M α β T n) (3*η) ∧
      Pass K E (M+1) (proposedScore S₀ H e M α β T n) level ∧
      ∀ v loss, Close K E (M+1) (proposedScore S₀ H e M α β T n) v loss →
        Pass K E (M+1) v (level-loss) ∧ NewPass K E M v (3*η-loss) := by
  obtain ⟨n,hn,hnew,hmodel,hcomp⟩ :=
    pick_step _ (proposedScore S₀ H e M α β T) hσ sep hc hη hlevel prior (old_scores hpre)
      (fun i hi hp hp' => (flight i hi hp hp').flight hf)
      (fun i a t ha => (half i a t ha).moving ha hpre hamp)
  exact ⟨n,hn,propose_bounded he hn,propose_before e M _ n,hnew,hmodel,hcomp⟩

/-- A single uniform loss controls all tests at a fixed stage of the clock. -/
theorem pathScore_close {U V : Label → ℕ → Op} {B C : ℝ} {w : ℕ → ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hw : ∀ s < middle S₀ H e M, 0 ≤ w s)
    (bounds : ∀ i a b, MarkTest K E i a b → b ≤ M →
      ‖α i a‖ ≤ B ∧ ‖β i b‖ ≤ B ∧
      ProductBound (U i) (outCut S₀ H e a) (inCut S₀ H e b) B ∧
      ProductBound (V i) (outCut S₀ H e a) (inCut S₀ H e b) B)
    (step : ∀ i a b, MarkTest K E i a b → b ≤ M →
      ∀ s, outCut S₀ H e a ≤ s → s < inCut S₀ H e b → ‖U i s - V i s‖ ≤ C * w s) :
    Close K E M (pathScore S₀ H e α β U) (pathScore S₀ H e α β V)
      (B^4 * C * ∑ s ∈ range (middle S₀ H e M), w s) :=
  cutScore_close hB hC hw (fun i a b t hb =>
    ⟨(in_le_middle ..).trans ((middle_strict S₀ H e).monotone hb),bounds i a b t hb⟩) step

end Kirchhoff.Weights.Phase
