module

public import Kirchhoff.Slow.PendulumEstimate
public import Kirchhoff.Slow.ScheduleInverse

@[expose] public section

/-!
# Simultaneous matching for the connection and its two end codes

Every comparison in this file is with a complete slow block. The left
repetition uses a one-unit stay. The right repetition uses the ordered
pair of quarter periods. Both share their estimates with the intervening
finite schedule before a common detuning is taken.
-/

noncomputable section

namespace Kirchhoff.Slow.Estimate

open Set Filter Topology
open Kirchhoff.Itinerary
open Discretize Pendulum Schedule Matching

/-- The same data index the three applications of block matching. -/
inductive Route
  | connecting
  | issuer
  | receiver
  deriving DecidableEq

namespace Route

def script (α L β H : ℝ) (p : List Point) : Route → ℤ → List Stay
  | .connecting => stays α L β H p
  | .issuer => fun _ => past
  | .receiver => fun _ => future α L β H

def mark (α L β H : ℝ) (p : List Point) : Route → ℤ → Point
  | .connecting => orbit α L β H p
  | .issuer => fun _ => left
  | .receiver => fun _ => 0

def derivative (α L β H : ℝ) (p : List Point) : Route → ℤ → Point →L[ℝ] Point
  | .connecting => linear α L β H p
  | .issuer => fun _ => fderiv ℝ (flow α L 1) left
  | .receiver => fun _ => fderiv ℝ (cycle α L β H) 0


def stream (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ) : Route → ℤ → Word
  | .connecting => code W α L β H p ε
  | .issuer => fun _ => W false
  | .receiver => periodic W α L β H ε

def wordIndex (α L β H : ℝ) (p : List Point) (ε : ℝ) : Route → ℤ → ℤ
  | .connecting => wordStart α L β H p ε
  | .issuer => fun k => k * words ε past
  | .receiver => fun k => k * words ε (future α L β H)

def hitIndex (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    (r : Route) (k : ℤ) := start (stream W α L β H p ε r) (wordIndex α L β H p ε r k)

/-- A single common bound for the finitely many types of slow block. -/
def maxThree (α L β H : ℝ) (p : List Point) (g : List Stay → ℝ) :=
  max (g (stays α L β H p (-1))) (max (g (stays α L β H p 0)) (g (stays α L β H p 1)))

theorem script_cases (α L β H : ℝ) (p : List Point) (r : Route) (k : ℤ) :
    script α L β H p r k = stays α L β H p (-1) ∨
    script α L β H p r k = stays α L β H p 0 ∨
    script α L β H p r k = stays α L β H p 1 := by
  cases r with
  | connecting =>
    simp only [script]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · exact Or.inl (by simp [stays, hk])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simp [stays, hk.ne', not_lt.mpr hk.le]))
  | issuer => exact Or.inl (by simp [script, stays])
  | receiver => exact Or.inr (Or.inr (by simp [script, stays]))

theorem script_eq (α L β H : ℝ) (p : List Point) (r : Route) (k : ℤ) :
    ∃ j : ℤ, script α L β H p r k = stays α L β H p j := by
  rcases script_cases α L β H p r k with h | h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem le_maxThree (α L β H : ℝ) (p : List Point) (g : List Stay → ℝ)
    (r : Route) (k : ℤ) : g (script α L β H p r k) ≤ maxThree α L β H p g := by
  rcases script_cases α L β H p r k with h | h | h <;> rw [h]
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)


section Coding

variable {α L β H ε : ℝ} {p : List Point} {W : Bool → Word}

theorem reads (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    (r : Route) (k : ℤ) :
    Reads (stream W α L β H p ε r) W ε (script α L β H p r k) (wordIndex α L β H p ε r k) := by
  cases r with
  | connecting => exact Schedule.reads _ _ _ _ _ _ _ _
  | issuer =>
    intro i hi
    simp [script, past] at hi
    simp [stream, script, past, lookup, hi]
  | receiver =>
    intro i hi
    have hm := (periodic_words W α L β H ε).int_mul k (i : ℤ)
    simp only [Int.cast_id] at hm
    simp only [stream, wordIndex, script, add_comm _ (i : ℤ)]
    exact hm.trans (by simpa using periodic_reads W α L β H ε i hi)

theorem wordIndex_next (α L β H : ℝ) (p : List Point) (ε : ℝ) (r : Route) (k : ℤ) :
    wordIndex α L β H p ε r (k + 1) =
      wordIndex α L β H p ε r k + words ε (script α L β H p r k) := by
  cases r with
  | connecting => exact wordStart_next _ _ _ _ _ _ _
  | issuer | receiver => simp only [wordIndex, script, add_mul, one_mul]

theorem hitIndex_next (W : Bool → Word) (α L β H : ℝ) (p : List Point) (ε : ℝ)
    (r : Route) (k : ℤ) : hitIndex W α L β H p ε r (k+1) =
      hitIndex W α L β H p ε r k + hits W ε (script α L β H p r k) := by
  unfold hitIndex
  rw [wordIndex_next]
  exact (reads W α L β H p ε r k).advance

theorem hitIndex_strict (W : Bool → Word) (hp : p ≠ []) {n : ℕ}
    (he : Long α L β H p n ε) (r : Route) : StrictMono (hitIndex W α L β H p ε r) := by
  apply strictMono_int_of_lt_succ
  intro k
  obtain ⟨j,hj⟩ := script_eq α L β H p r k
  rw [hitIndex_next, hj]
  exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (he.hits_pos hp W j))

/-- Words and elementary returns use separate indices on all three codes. -/
def partition (W : Bool → Word) (hp : p ≠ []) {n : ℕ}
    (he : Long α L β H p n ε) (r : Route) : Partition :=
  ⟨hitIndex W α L β H p ε r, hitIndex_strict W hp he r⟩

theorem partition_length (W : Bool → Word) (hp : p ≠ []) {n : ℕ}
    (he : Long α L β H p n ε) (r : Route) (k : ℤ) :
    (partition W hp he r).length k = hits W ε (script α L β H p r k) := by
  rw [Partition.length, partition]
  simp only [hitIndex_next W α L β H p ε r k, add_sub_cancel_left, Int.toNat_natCast]

end Coding


section Aligned

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Only the block indexing, reference point and linearization are fixed by
the schedule. The fast and slow elementary returns are verified separately. -/
structure Aligned (r : Route) (W : Bool → Word) (α L β H : ℝ) (p : List Point)
    (ε : ℝ) (S : Matching.System Z Point) : Prop where
  start : S.blocks.start = hitIndex W α L β H p ε r
  point : S.p = mark α L β H p r
  linear : S.D = derivative α L β H p r

variable {r : Route} {W : Bool → Word} {α L β H ε : ℝ} {p : List Point}
  {S : Matching.System Z Point}

theorem Aligned.length (hs : Aligned r W α L β H p ε S) (k : ℤ) :
    S.blocks.length k = hits W ε (script α L β H p r k) := by
  rw [Partition.length, hs.start, hitIndex_next, add_sub_cancel_left, Int.toNat_natCast]

theorem mark_step (hc : Connection α L β H p) (r : Route) (k : ℤ) :
    mark α L β H p r (k+1) =
      target (params α L β H) (script α L β H p r k) (mark α L β H p r k) := by
  cases r with
  | connecting => simp only [mark, script, target_stays, hc.step]
  | issuer => simp only [mark, script, target_past, flow_left]
  | receiver => simp only [mark, script, target_future, cycle_zero]

theorem derivative_eq (α L β H : ℝ) (p : List Point) (r : Route) (k : ℤ) :
    derivative α L β H p r k =
    fderiv ℝ (target (params α L β H) (script α L β H p r k)) (mark α L β H p r k) := by
  cases r <;> simp only [derivative, mark, script, target_stays, target_past, target_future, linear]


/-- One radius contains the two fixed points and all the intervening block
starts. It is chosen using the continuous schedule alone. -/
theorem mark_bound (hc : Connection α L β H p) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r k, ‖mark α L β H p r k‖ ≤ R := by
  let z := orbit α L β H p
  obtain ⟨a,ha⟩ := eventually_atBot.mp
    (hc.left_limit.norm.eventually (gt_mem_nhds (lt_add_one ‖left‖)))
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (hc.right_limit.norm.eventually (gt_mem_nhds (lt_add_one ‖(0 : Point)‖)))
  let K := ∑ k ∈ Finset.Icc a b, ‖z k‖
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨‖left‖ + 1 + K, by positivity, ?_⟩
  intro r k
  cases r with
  | issuer => change ‖left‖ ≤ _; linarith
  | receiver => rw [mark]; simp only [norm_zero]; positivity
  | connecting =>
    change ‖z k‖ ≤ _
    by_cases h : k ≤ a
    · have hx : ‖z k‖ < ‖left‖ + 1 := ha k h
      linarith
    by_cases h' : b ≤ k
    · have hx : ‖z k‖ < ‖(0 : Point)‖ + 1 := hb k h'
      rw [norm_zero] at hx
      linarith [norm_nonneg left]
    have hz : ‖z k‖ ≤ K := Finset.single_le_sum
      (f := fun i => ‖z i‖) (fun i _ => norm_nonneg _)
      (show k ∈ Finset.Icc a b from Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact hz.trans (le_add_of_nonneg_left (by positivity))


theorem slow_solvers (hc : Connection α L β H p)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hLH : L < H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r, ∃ G : SolutionOperator (derivative α L β H p r), ‖G.op‖ ≤ K := by
  obtain ⟨K,U,V,W,hK,hU,hV,hW⟩ := hc.solvers hα hL hβ hLH
  refine ⟨K,hK,fun r => ?_⟩
  cases r
  · exact ⟨U,hU⟩
  · exact ⟨V,hV⟩
  · exact ⟨W,hW⟩

theorem script_positive (hc : Connection α L β H p)
    (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hLH : L < H) (r : Route) (k : ℤ) :
    Positive (script α L β H p r k) := by
  obtain ⟨j,hj⟩ := script_eq α L β H p r k
  rw [hj]
  exact positive_stays hα hL hβ (hL.trans hLH) hc.positive j

theorem Aligned.duration (hs : Aligned r W α L β H p ε S)
    (hc : Connection α L β H p) (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β)
    (hLH : L < H) (he : 0 < ε) (k : ℤ) :
    (S.blocks.length k : ℝ) * ε ≤ 90 * total α L β H p := by
  obtain ⟨j,hj⟩ := script_eq α L β H p r k
  rw [hs.length k, hj]
  exact block_time W hα hL hβ (hL.trans hLH) hc.positive he j

variable {R γ M C₀ : ℝ}

/-- The two endpoint comparisons are uniform on the three kinds of block.
The derivative is that of the true composition with the fast input frozen. -/
theorem Aligned.endpoint (hs : Aligned r W α L β H p ε S)
    (hc : Connection α L β H p) (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β)
    (hLH : L < H) (he : 0 < ε) (he' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hsmall : 180 * ε * M ≤ 1) (hR : ∀ k, ‖S.p k‖ ≤ R)
    (hM : maxThree α L β H p (threshold (params α L β H) R) ≤ M)
    (hC : maxThree α L β H p (price M γ) ≤ C₀)
    (hcheck : ∀ k, Checks (params α L β H) W γ ε M (S.pull k) 0
      (script α L β H p r k) (S.p k)) (k : ℤ) :
    ‖S.advance ε k (S.blocks.length k) (0, S.p k) - S.p (k + 1)‖ ≤ C₀ * ε ∧
    ‖fderiv ℝ (fun u => S.advance ε k (S.blocks.length k) (0,u)) (S.p k) - S.D k‖ ≤
      C₀ * ε := by
  have hp := script_positive hc hα hL hβ hLH r k
  have hm := (le_maxThree α L β H p (threshold (params α L β H) R) r k).trans hM
  have hu := advances_c1 he he' hγ hγ' hsmall (fun t ht => (hp t ht).le) hm
    (hR k) (hcheck k)
  have ht := mul_le_mul_of_nonneg_right
    ((le_maxThree α L β H p (price M γ) r k).trans hC) he.le
  have hstep : S.p (k + 1) =
      target (params α L β H) (script α L β H p r k) (S.p k) := by
    rw [hs.point, mark_step hc r k]
  have hderiv : S.D k =
      fderiv ℝ (target (params α L β H) (script α L β H p r k)) (S.p k) := by
    rw [hs.linear, hs.point, derivative_eq]
  rw [hs.length k, hstep, hderiv]
  exact ⟨hu.value.trans ht, hu.deriv.trans ht⟩

end Aligned
end Route
end Kirchhoff.Slow.Estimate
