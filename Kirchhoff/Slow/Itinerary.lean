module

public import Kirchhoff.Slow.FiniteSchedule
public import Kirchhoff.Dynamics.WordPath

@[expose] public section

/-!
# From a limiting schedule to marked elementary returns

Time is measured in whole words. A word has either one or ninety hits.
We give separate indices for the word beginnings and for the elementary
returns, and expand each stay using the same floor count in both indices.
-/

noncomputable section

open Filter Topology Set
open Kirchhoff.Itinerary

namespace Kirchhoff.Slow.Schedule

abbrev Stay := Bool × ℝ

/-- The letter is true for H and false for L. -/
def past : List Stay := [(false, 1)]

def middle (p : List (ℝ × ℝ)) : List Stay :=
  p.flatMap fun t => [(true, t.1), (false, t.2)]

def future (α L β H : ℝ) : List Stay :=
  [(true, Pendulum.quarterTime β H), (false, Pendulum.quarterTime α L)]

def stays (α L β H : ℝ) (p : List (ℝ × ℝ)) (k : ℤ) : List Stay :=
  if k < 0 then past else if k = 0 then middle p else future α L β H

/-- The number of full copies, counted without reference to their hit lengths. -/
def words (ε : ℝ) (q : List Stay) : ℕ :=
  (q.map fun t => ⌊t.2 / ε⌋₊).sum

/-- Elementary lengths retain every hit in the long word. -/
def hits (W : Bool → Word) (ε : ℝ) (q : List Stay) : ℕ :=
  (q.map fun t => ⌊t.2 / ε⌋₊ * (W t.1).hits).sum

/-- The word at a natural offset within a finite list of stays.
Only offsets strictly below the word count are used. -/
def lookup (W : Bool → Word) (ε : ℝ) : List Stay → ℕ → Word
  | [], _ => W false
  | t :: q, i => if i < ⌊t.2 / ε⌋₊ then W t.1 else lookup W ε q (i - ⌊t.2 / ε⌋₊)

/-- Words and hits both have index zero at the first switch. -/
def wordStart (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (k : ℤ) : ℤ :=
  if k ≤ 0 then k * words ε past
  else words ε (middle p) + (k-1) * words ε (future α L β H)

/-- Periodic extension of the two quarter stays in word units. -/
def periodic (W : Bool → Word) (α L β H ε : ℝ) (i : ℤ) : Word :=
  if i % (words ε (future α L β H) : ℤ) < (⌊Pendulum.quarterTime β H / ε⌋₊ : ℤ)
  then W true else W false

/-- The whole two-sided word sequence. -/
def code (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (i : ℤ) : Word :=
  if i < 0 then W false else
  if i < words ε (middle p) then lookup W ε (middle p) i.toNat else
    periodic W α L β H ε (i - words ε (middle p))

/-- The corresponding marked elementary times. -/
def hitStart (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (k : ℤ) : ℤ :=
  start (code W α L β H p ε) (wordStart α L β H p ε k)

/-- The restriction of the full word code to a segment. -/
def Reads (σ : ℤ → Word) (W : Bool → Word) (ε : ℝ) (q : List Stay) (a : ℤ) : Prop :=
  ∀ i : ℕ, i < words ε q → σ (a + i) = lookup W ε q i

variable {σ : ℤ → Word} {W : Bool → Word} {ε : ℝ} {q r : List Stay} {a : ℤ}

@[simp] theorem words_nil (ε : ℝ) : words ε [] = 0 := rfl
@[simp] theorem hits_nil (W : Bool → Word) (ε : ℝ) : hits W ε [] = 0 := rfl

@[simp] theorem words_cons (ε : ℝ) (t : Stay) (q : List Stay) :
    words ε (t :: q) = ⌊t.2 / ε⌋₊ + words ε q := by simp [words]

@[simp] theorem hits_cons (W : Bool → Word) (ε : ℝ) (t : Stay) (q : List Stay) :
    hits W ε (t :: q) = ⌊t.2 / ε⌋₊ * (W t.1).hits + hits W ε q := by simp [hits]

@[simp] theorem words_append (ε : ℝ) (q r : List Stay) :
    words ε (q ++ r) = words ε q + words ε r := by simp [words]

@[simp] theorem hits_append (W : Bool → Word) (ε : ℝ) (q r : List Stay) :
    hits W ε (q ++ r) = hits W ε q + hits W ε r := by simp [hits]


theorem Reads.head {t : Stay} (h : Reads σ W ε (t :: q) a) (i : ℕ)
    (hi : i < ⌊t.2 / ε⌋₊) : σ (a + i) = W t.1 := by
  rw [h i (by rw [words_cons]; omega), lookup, ite_eq_left hi]

theorem Reads.tail {t : Stay} (h : Reads σ W ε (t :: q) a) :
    Reads σ W ε q (a + ⌊t.2 / ε⌋₊) := by
  intro i hi
  rw [add_assoc, ← Nat.cast_add, h _ (by rw [words_cons]; omega), lookup,
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem Reads.advance (h : Reads σ W ε q a) :
    start σ (a + words ε q) = start σ a + hits W ε q := by
  induction q generalizing a with
  | nil => simp
  | cons t q ih =>
    have hhead (n : ℕ) (hn : n ≤ ⌊t.2 / ε⌋₊) :
        start σ (a + n) = start σ a + n * (W t.1).hits := by
      induction n with
      | zero => simp
      | succ n ih' =>
        rw [Nat.cast_succ, ← add_assoc, start_succ, h.head n hn, ih' (by omega)]
        ring
    rw [words_cons, hits_cons, Nat.cast_add, Nat.cast_add, Nat.cast_mul, ← add_assoc,
      ih h.tail, hhead _ le_rfl, add_assoc]

theorem Reads.split (h : Reads σ W ε (q ++ r) a) :
    Reads σ W ε q a ∧ Reads σ W ε r (a + words ε q) := by
  induction q generalizing a with
  | nil => exact ⟨by simp [Reads], by simpa using h⟩
  | cons t q ih =>
    obtain ⟨h₁,h₂⟩ := ih h.tail
    refine ⟨?_, by rw [words_cons, Nat.cast_add, ← add_assoc]; exact h₂⟩
    intro i hi
    rw [words_cons] at hi
    rw [lookup]
    split
    · exact h.head i (by assumption)
    · have h' := h₁ (i - ⌊t.2 / ε⌋₊) (by omega)
      rwa [show a + ⌊t.2 / ε⌋₊ + ↑(i - ⌊t.2 / ε⌋₊) = a + i by omega] at h'

/-- A chunk begins at a known word index and a known elementary
offset. The i-th word is normalized to its first hit. -/
theorem Reads.chunk {t : Stay} (h : Reads σ W ε (q ++ t :: r) a)
    {i : ℕ} (hi : i < ⌊t.2 / ε⌋₊) :
    σ (a + words ε q + i) = W t.1 ∧
    start σ (a + words ε q + i) =
      start σ a + hits W ε q + i * (W t.1).hits := by
  obtain ⟨h₁, h₂⟩ := h.split
  refine ⟨h₂.head i hi, ?_⟩
  induction i with
  | zero => simp [h₁.advance]
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc, start_succ, h₂.head i (by omega), ih (by omega)]
    ring


/-! ## The three block types -/

variable {α L β H : ℝ} {p : List (ℝ × ℝ)} {k : ℤ}

@[simp] theorem wordStart_zero (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) :
    wordStart α L β H p ε 0 = 0 := by simp [wordStart]

@[simp] theorem wordStart_one (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) :
    wordStart α L β H p ε 1 = words ε (middle p) := by simp [wordStart]

@[simp] theorem hitStart_zero (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) :
    hitStart W α L β H p ε 0 = 0 := by simp [hitStart]

theorem wordStart_next (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (k : ℤ) :
    wordStart α L β H p ε (k+1) =
      wordStart α L β H p ε k + words ε (stays α L β H p k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [wordStart, ite_eq_left (by omega), wordStart, ite_eq_left hk.le,
      stays, ite_eq_left hk, add_mul, one_mul]
  · simp [stays]
  · rw [wordStart, ite_eq_right (by omega), wordStart, ite_eq_right hk.not_ge,
      stays, ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne']
    ring

theorem code_left (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ)
    {i : ℤ} (hi : i < 0) : code W α L β H p ε i = W false := by
  rw [code, ite_eq_left hi]

theorem code_right (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ)
    {i : ℤ} (hi : 0 ≤ i) :
    code W α L β H p ε (wordStart α L β H p ε 1 + i) = periodic W α L β H ε i := by
  rw [wordStart_one, code, ite_eq_right (by omega), ite_eq_right (by omega),
    add_sub_cancel_left]

theorem periodic_words (W : Bool → Word) (α L β H ε : ℝ) :
    Function.Periodic (periodic W α L β H ε) (words ε (future α L β H) : ℤ) := by
  intro i
  simp only [periodic, Int.add_emod_right]

theorem periodic_reads (W : Bool → Word) (α L β H ε : ℝ) :
    Reads (periodic W α L β H ε) W ε (future α L β H) 0 := by
  intro i hi
  rw [zero_add, periodic, Int.emod_eq_of_lt (by omega) (by omega)]
  simp [future, lookup]


theorem reads (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (k : ℤ) :
    Reads (code W α L β H p ε) W ε (stays α L β H p k) (wordStart α L β H p ε k) := by
  intro i hi
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hend : wordStart α L β H p ε (k+1) ≤ 0 := by
      rw [wordStart, ite_eq_left (by omega)]
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
    rw [wordStart_next] at hend
    rw [code_left _ _ _ _ _ _ _ (by omega), stays, ite_eq_left hk]
    simp [past, lookup]
  · simp only [stays, lt_self_iff_false, ite_false, ite_true] at hi ⊢
    rw [wordStart_zero, zero_add, code, ite_eq_right (by omega), ite_eq_left (by omega),
      Int.toNat_natCast]
  · rw [stays, ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne'] at hi ⊢
    have hindex : wordStart α L β H p ε k + i =
        wordStart α L β H p ε 1 + (i + (k-1) * (words ε (future α L β H) : ℤ)) := by
      rw [wordStart_one, wordStart, ite_eq_right hk.not_ge]
      ring
    have hnonneg : 0 ≤ (k-1) * (words ε (future α L β H) : ℤ) :=
      mul_nonneg (by omega) (by positivity)
    have hperiod := (periodic_words W α L β H ε).int_mul (k-1) i
    simp only [Int.cast_id] at hperiod
    rw [hindex, code_right _ _ _ _ _ _ _ (by omega), hperiod]
    simpa using periodic_reads W α L β H ε i hi

theorem hitStart_next (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (k : ℤ) :
    hitStart W α L β H p ε (k+1) =
      hitStart W α L β H p ε k + hits W ε (stays α L β H p k) := by
  unfold hitStart
  rw [wordStart_next]
  exact (reads W α L β H p ε k).advance

theorem hitStart_length (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) (k : ℤ) :
    (hitStart W α L β H p ε (k+1) - hitStart W α L β H p ε k).toNat =
      hits W ε (stays α L β H p k) := by
  rw [hitStart_next, add_sub_cancel_left, Int.toNat_natCast]

theorem chunk {t : Stay} (h : stays α L β H p k = q ++ t :: r) (W : Bool → Word)
    (ε : ℝ) {i : ℕ} (hi : i < ⌊t.2 / ε⌋₊) :
    code W α L β H p ε (wordStart α L β H p ε k + words ε q + i) = W t.1 ∧
    start (code W α L β H p ε) (wordStart α L β H p ε k + words ε q + i) =
      hitStart W α L β H p ε k + hits W ε q + i * (W t.1).hits := by
  have hc := reads W α L β H p ε k
  rw [h] at hc
  exact hc.chunk hi


/-- The entire local window used in the geometric estimate lies
inside the designated stay, even when a longer run crosses a block
boundary. -/
theorem chunk_window {t : Stay} (h : stays α L β H p k = q ++ t :: r)
    (W : Bool → Word) (ε : ℝ) {i d : ℕ} (hl : d ≤ i) (hr : i + d < ⌊t.2 / ε⌋₊)
    (j : ℤ) (hj : wordStart α L β H p ε k + words ε q + i - d ≤ j)
    (hj' : j ≤ wordStart α L β H p ε k + words ε q + i + d) :
    code W α L β H p ε j = W t.1 := by
  let n := (j - (wordStart α L β H p ε k + words ε q)).toNat
  have hn : n < ⌊t.2 / ε⌋₊ := by unfold n; omega
  rw [show j = wordStart α L β H p ε k + words ε q + n by unfold n; omega]
  exact (chunk h W ε hn).1

/-- Shift to the hit coordinate at any of the elementary returns of
the i-th word; the same two-sided window is valid there. -/
theorem chunk_labels {t : Stay} (h : stays α L β H p k = q ++ t :: r)
    (W : Bool → Word) (ε : ℝ) {i d ℓ : ℕ} (hl : d ≤ i) (hr : i + d < ⌊t.2 / ε⌋₊)
    (hℓ : ℓ < (W t.1).hits) (j : ℤ)
    (hj : hitStart W α L β H p ε k + hits W ε q + i * (W t.1).hits + ℓ - d ≤ j)
    (hj' : j ≤ hitStart W α L β H p ε k + hits W ε q + i * (W t.1).hits + ℓ + d) :
    labels (code W α L β H p ε) j =
      labels (fun _ => W t.1)
        (j - (hitStart W α L β H p ε k + hits W ε q + i * (W t.1).hits)) := by
  have he := (chunk h W ε (i := i) (by omega)).2
  rw [← he] at hj hj' ⊢
  exact labels_agree (chunk_window h W ε hl hr) hℓ j hj hj'


/-! ## Exact identification of both tails -/

theorem labels_left (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ)
    {i : ℤ} (hi : i < 0) :
    labels (code W α L β H p ε) i = labels (fun _ => W false) i := by
  let σ := code W α L β H p ε
  obtain ⟨r, ⟨hlo, hhi⟩, _⟩ := existsUnique_word σ i
  have hr : r < 0 :=
    (start_strictMono σ).lt_iff_lt.mp (by rw [start_zero]; exact hlo.trans_lt hi)
  apply labels_same_offset (m := r) hlo hhi (code_left W α L β H p ε hr)
  have hs := start_translate σ (fun _ => W false) 0 0 r
    (fun t ht ht' => code_left W α L β H p ε (by omega))
  simp only [zero_add, start_zero, sub_zero] at hs
  rw [hs]

theorem labels_right (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ)
    {i : ℤ} (hi : 0 ≤ i) :
    labels (code W α L β H p ε) (hitStart W α L β H p ε 1 + i) =
      labels (periodic W α L β H ε) i := by
  let τ := periodic W α L β H ε
  obtain ⟨r, ⟨hlo, hhi⟩, _⟩ := existsUnique_word τ i
  have hr : 0 ≤ r := by
    have hr' : 0 < r + 1 :=
      (start_strictMono τ).lt_iff_lt.mp (by rw [start_zero]; exact hi.trans_lt hhi)
    omega
  symm
  apply labels_same_offset hlo hhi (code_right W α L β H p ε hr).symm
  have hs := start_translate (code W α L β H p ε) τ (wordStart α L β H p ε 1) 0 r
    (fun t ht ht' => by
      rw [zero_add]
      exact code_right W α L β H p ε (by omega))
  simp only [zero_add, start_zero, sub_zero] at hs
  unfold hitStart
  omega

theorem periodic_hits (W : Bool → Word) (α L β H ε : ℝ) :
    Function.Periodic (labels (periodic W α L β H ε)) (hits W ε (future α L β H) : ℤ) := by
  have h := (periodic_reads W α L β H ε).advance
  simp only [zero_add, start_zero] at h
  rw [← h]
  exact periodic_labels (periodic_words _ _ _ _ _ _)

theorem path (W : Bool → Word) (α L β H : ℝ) (p : List (ℝ × ℝ)) (ε : ℝ) :
    Path (labels (code W α L β H p ε)) := path_labels _


/-! ## Uniform estimates and strict partitions -/

def Positive (q : List Stay) : Prop := ∀ t ∈ q, 0 < t.2

def duration (q : List Stay) : ℝ := (q.map Prod.snd).sum

/-- A common slow-time bound for an entire block, independent of ε. -/
def total (α L β H : ℝ) (p : List (ℝ × ℝ)) : ℝ :=
  duration past + duration (middle p) + duration (future α L β H)

theorem positive_past : Positive past := by simp [Positive, past]

theorem positive_middle (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2) : Positive (middle p) := by
  intro t ht
  obtain ⟨w, hw, hmem⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact (hp w hw).1
  · exact (hp w hw).2

theorem positive_future (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H) :
    Positive (future α L β H) := by
  simp [Positive, future, Pendulum.quarterTime_pos hβ hH, Pendulum.quarterTime_pos hα hL]

theorem positive_stays (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H)
    (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2) (k : ℤ) :
    Positive (stays α L β H p k) := by
  unfold stays
  split
  · exact positive_past
  · split
    · exact positive_middle hp
    · exact positive_future hα hL hβ hH

theorem duration_nonneg (hq : Positive q) : 0 ≤ duration q := by
  induction q with
  | nil => simp [duration]
  | cons t q ih =>
    rw [duration, List.map_cons, List.sum_cons]
    exact add_nonneg (hq t (List.mem_cons_self ..)).le
      (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)))

theorem duration_le_total (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H)
    (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2) (k : ℤ) :
    duration (stays α L β H p k) ≤ total α L β H p := by
  have h₁ := duration_nonneg positive_past
  have h₂ := duration_nonneg (positive_middle hp)
  have h₃ := duration_nonneg (positive_future hα hL hβ hH)
  unfold stays total
  split_ifs <;> linarith

theorem hits_le_words (W : Bool → Word) (ε : ℝ) (q : List Stay) :
    hits W ε q ≤ 90 * words ε q := by
  induction q with
  | nil => simp
  | cons t q ih =>
    rw [words_cons, hits_cons, mul_add, mul_comm ⌊t.2 / ε⌋₊]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (show (W t.1).hits ≤ 90 by cases W t.1 <;> simp)) ih

theorem words_time (hq : Positive q) (hε : 0 < ε) :
    (words ε q : ℝ) * ε ≤ duration q := by
  induction q with
  | nil => simp [duration]
  | cons t q ih =>
    rw [words_cons, Nat.cast_add, add_mul, duration, List.map_cons, List.sum_cons]
    exact add_le_add
      ((le_div_iff₀ hε).mp (Nat.floor_le (div_pos (hq t (List.mem_cons_self ..)) hε).le))
      (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)))

theorem hits_time (W : Bool → Word) (hq : Positive q) (hε : 0 < ε) :
    (hits W ε q : ℝ) * ε ≤ 90 * duration q := by
  calc
    _ ≤ ((90 * words ε q : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hits_le_words W ε q)) hε.le
    _ = 90 * ((words ε q : ℝ) * ε) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (words_time hq hε) (by norm_num)

theorem block_time (W : Bool → Word) (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β)
    (hH : 0 < H) (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2) (hε : 0 < ε) (k : ℤ) :
    (hits W ε (stays α L β H p k) : ℝ) * ε ≤ 90 * total α L β H p :=
  (hits_time W (positive_stays hα hL hβ hH hp k) hε).trans
    (mul_le_mul_of_nonneg_left (duration_le_total hα hL hβ hH hp k) (by norm_num))


/-- Every stay contains more than n full words, simultaneously on
all blocks. This statement is quantified after fixing the schedule. -/
def Long (α L β H : ℝ) (p : List (ℝ × ℝ)) (n : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ k, ∀ t ∈ stays α L β H p k, n < ⌊t.2 / ε⌋₊

theorem eventually_many (hq : Positive q) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ q, n < ⌊t.2 / ε⌋₊ := by
  induction q with
  | nil => simp
  | cons t q ih =>
    have ht := hq t (List.mem_cons_self ..)
    have ha : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    filter_upwards [ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)),
      Ioo_mem_nhdsGT (div_pos ht ha)] with ε htail hε
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine Nat.le_floor ((le_div_iff₀ hε.1).mpr ?_)
      rw [mul_comm]
      exact ((lt_div_iff₀ ha).mp hε.2).le
    · exact htail x hx

theorem eventually_long (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (hH : 0 < H)
    (hp : ∀ t ∈ p, 0 < t.1 ∧ 0 < t.2) (n : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Long α L β H p n ε := by
  filter_upwards [self_mem_nhdsWithin, eventually_many positive_past n,
    eventually_many (positive_middle hp) n, eventually_many (positive_future hα hL hβ hH) n]
    with ε hε h₁ h₂ h₃
  refine ⟨hε, fun k => ?_⟩
  unfold stays
  split_ifs
  · exact h₁
  · exact h₂
  · exact h₃

theorem stays_ne_nil (hp : p ≠ []) (α L β H : ℝ) (k : ℤ) :
    stays α L β H p k ≠ [] := by
  unfold stays
  split_ifs
  · simp [past]
  · cases p with
    | nil => contradiction
    | cons t p => simp [middle]
  · simp [future]

theorem Long.words_pos {n : ℕ} (h : Long α L β H p n ε) (hp : p ≠ []) (k : ℤ) :
    0 < words ε (stays α L β H p k) := by
  obtain ⟨t,q,he⟩ := List.exists_cons_of_ne_nil (stays_ne_nil hp α L β H k)
  have ht := h.2 k t (by rw [he]; exact List.mem_cons_self ..)
  rw [he, words_cons]
  omega

theorem Long.wordStart_strict {n : ℕ} (h : Long α L β H p n ε) (hp : p ≠ []) :
    StrictMono (wordStart α L β H p ε) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [wordStart_next]
  exact lt_add_of_pos_right _ (Int.natCast_pos.mpr (h.words_pos hp k))

theorem Long.hitStart_strict {n : ℕ} (h : Long α L β H p n ε) (hp : p ≠ [])
    (W : Bool → Word) : StrictMono (hitStart W α L β H p ε) :=
  (start_strictMono _).comp (h.wordStart_strict hp)

theorem Long.hits_pos {n : ℕ} (h : Long α L β H p n ε) (hp : p ≠ [])
    (W : Bool → Word) (k : ℤ) : 0 < hits W ε (stays α L β H p k) := by
  have hlt := h.hitStart_strict hp W (show k < k+1 by omega)
  rw [hitStart_next] at hlt
  omega

/-- Combining the continuous connection with the discrete coding
leaves an entire punctured interval of eligible detunings. -/
theorem partition_exists (hα : 0 < α) (hL : 0 < L) (hβ : 0 < β) (h : L < H) :
    ∃ p : List (ℝ × ℝ), Pendulum.Connection α L β H p ∧
      ∀ n : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, Long α L β H p n ε ∧
        ∀ W : Bool → Word, StrictMono (hitStart W α L β H p ε) ∧
          ∀ k : ℤ, 0 < hits W ε (stays α L β H p k) ∧
            (hits W ε (stays α L β H p k) : ℝ) * ε ≤ 90 * total α L β H p := by
  obtain ⟨p, hc⟩ := Pendulum.limiting_connection hα hL hβ h
  refine ⟨p, hc, fun n => ?_⟩
  filter_upwards [eventually_long hα hL hβ (hL.trans h) hc.positive n] with ε hε
  exact ⟨hε, fun W => ⟨hε.hitStart_strict hc.nonempty W, fun k =>
    ⟨hε.hits_pos hc.nonempty W k, block_time W hα hL hβ (hL.trans h) hc.positive hε.1 k⟩⟩⟩


/-- A contiguous interval of full words, in the signed indices used
by the locality estimate. -/
theorem chunk_run {t : Stay} (h : stays α L β H p k = q ++ t :: r)
    (W : Bool → Word) (ε : ℝ) (j : ℤ)
    (hj : wordStart α L β H p ε k + words ε q ≤ j)
    (hj' : j < wordStart α L β H p ε k + words ε q + ⌊t.2 / ε⌋₊) :
    code W α L β H p ε j = W t.1 := by
  let i := (j - (wordStart α L β H p ε k + words ε q)).toNat
  exact chunk_window h W ε (i := i) (d := 0) (by omega) (by unfold i; omega) j
    (by unfold i; omega) (by unfold i; omega)


/-- Every elementary hit splits into a complete prefix of stays, a
complete prefix of words in the next stay and an offset within one word.
The last offset is strictly less than the number of hits in that word. -/
theorem split_hit {n : ℕ} (hn : n < hits W ε q) :
    ∃ (l : List Stay) (t : Stay) (r : List Stay) (i j : ℕ),
      q = l ++ t :: r ∧ i < ⌊t.2 / ε⌋₊ ∧ j < (W t.1).hits ∧
      n = hits W ε l + (i * (W t.1).hits + j) := by
  induction q generalizing n with
  | nil => simp at hn
  | cons t q ih =>
    rw [hits_cons] at hn
    by_cases h : n < ⌊t.2 / ε⌋₊ * (W t.1).hits
    · have hm := (W t.1).hits_pos
      refine ⟨[], t, q, n / (W t.1).hits, n % (W t.1).hits, rfl,
        (Nat.div_lt_iff_lt_mul hm).mpr h, Nat.mod_lt _ hm, ?_⟩
      rw [hits_nil, zero_add, mul_comm, Nat.div_add_mod]
    · obtain ⟨l, u, r, i, j, he, hi, hj, hpos⟩ :=
        ih (n := n - ⌊t.2 / ε⌋₊ * (W t.1).hits) (by omega)
      exact ⟨t :: l, u, r, i, j, by rw [he, List.cons_append], hi, hj,
        by rw [hits_cons]; omega⟩

end Kirchhoff.Slow.Schedule
