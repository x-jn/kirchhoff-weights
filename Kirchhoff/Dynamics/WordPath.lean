module

public import Kirchhoff.Dynamics.Words
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# From a two-sided word code to elementary hits

The origin marks the first hit of the zeroth word. The two words have
different lengths. The function `start` converts a word index to a hit
index on either side of this mark.
-/

namespace Kirchhoff.Itinerary

inductive Word where
  | a
  | b
  deriving DecidableEq

def Word.nodes : Word → List Node
  | .a => A
  | .b => B

def Word.hits (P : Word) : ℕ := P.nodes.length

@[simp] theorem Word.hits_a : Word.a.hits = 1 := length_A
@[simp] theorem Word.hits_b : Word.b.hits = 90 := length_B

theorem Word.hits_pos (P : Word) : 0 < P.hits := by cases P <;> simp

def start (σ : ℤ → Word) (k : ℤ) : ℤ :=
  (∑ i ∈ Finset.range k.toNat, ((σ i).hits : ℤ)) -
  (∑ i ∈ Finset.range (-k).toNat, ((σ (-(i : ℤ) - 1)).hits : ℤ))

@[simp] theorem start_zero (σ : ℤ → Word) : start σ 0 = 0 := by simp [start]

theorem start_succ (σ : ℤ → Word) (k : ℤ) :
    start σ (k + 1) = start σ k + (σ k).hits := by
  unfold start
  by_cases hk : 0 ≤ k
  · rw [show (k+1).toNat = k.toNat + 1 by omega, Finset.sum_range_succ,
        show (-(k+1)).toNat = (-k).toNat by omega, show (k.toNat : ℤ) = k by omega]
    omega
  · rw [show (-k).toNat = (-(k+1)).toNat + 1 by omega, Finset.sum_range_succ,
        show (k+1).toNat = k.toNat by omega, show -((-(k+1)).toNat : ℤ) - 1 = k by omega]
    omega

theorem start_strictMono (σ : ℤ → Word) : StrictMono (start σ) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [start_succ]
  have := (σ k).hits_pos
  omega

/-- A complete word takes at least one elementary hit. -/
theorem start_sub_le (σ : ℤ → Word) {i j : ℤ} (hij : i ≤ j) :
    j - i ≤ start σ j - start σ i := by
  have h : Monotone (fun k => start σ k - k) := by
    apply monotone_int_of_le_succ
    intro k
    rw [start_succ]
    have := (σ k).hits_pos
    omega
  have := h hij
  dsimp at this
  omega

theorem existsUnique_word (σ : ℤ → Word) (n : ℤ) :
    ∃! k, start σ k ≤ n ∧ n < start σ (k + 1) := by
  have hu : ∃ b, ∀ k, start σ k ≤ n → k ≤ b := by
    refine ⟨max 0 n, ?_⟩
    intro k hk
    by_cases h : 0 ≤ k
    · have ht := start_sub_le σ h
      rw [start_zero] at ht
      omega
    · omega
  have hl : ∃ k, start σ k ≤ n := by
    refine ⟨min n 0, ?_⟩
    have ht := start_sub_le σ (min_le_right n 0)
    rw [start_zero] at ht
    omega
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => start σ i ≤ n) hu hl
  refine ⟨k, ⟨hk, lt_of_not_ge (fun h => ?_)⟩, ?_⟩
  · have := hmax (k + 1) h
    omega
  · rintro j ⟨hj, hj'⟩
    have hle := hmax j hj
    have hlt := (start_strictMono σ).lt_iff_lt.mp (hk.trans_lt hj')
    omega

noncomputable def wordAt (σ : ℤ → Word) (n : ℤ) : ℤ := (existsUnique_word σ n).choose

theorem wordAt_spec (σ : ℤ → Word) (n : ℤ) :
    start σ (wordAt σ n) ≤ n ∧ n < start σ (wordAt σ n + 1) :=
  (existsUnique_word σ n).choose_spec.1

theorem wordAt_eq {σ : ℤ → Word} {n k : ℤ} (hlo : start σ k ≤ n)
    (hhi : n < start σ (k + 1)) : wordAt σ n = k :=
  (existsUnique_word σ n).unique (wordAt_spec σ n) ⟨hlo, hhi⟩

theorem hit_lt {σ : ℤ → Word} {n k : ℤ}
    (hlo : start σ k ≤ n) (hhi : n < start σ (k + 1)) :
    (n - start σ k).toNat < (σ k).nodes.length := by
  rw [start_succ] at hhi
  change _ < (σ k).hits
  omega

/-- Expand the code by one hit for A and ninety hits for B. -/
noncomputable def labels (σ : ℤ → Word) (n : ℤ) : Node :=
  (σ (wordAt σ n)).nodes[(n - start σ (wordAt σ n)).toNat]'(hit_lt
    (wordAt_spec σ n).1 (wordAt_spec σ n).2)

theorem labels_get {σ : ℤ → Word} {n k : ℤ} (hlo : start σ k ≤ n)
    (hhi : n < start σ (k + 1)) :
    labels σ n = (σ k).nodes[(n - start σ k).toNat]'(hit_lt hlo hhi) := by
  obtain rfl := wordAt_eq hlo hhi
  rfl

theorem Word.val_node (P : Word) (i : ℕ) (hi : i < P.nodes.length) :
    P.nodes[i].val = if P = .a then 0 else i + 1 := by
  cases P with
  | a =>
    change i < Word.a.hits at hi
    rw [Word.hits_a] at hi
    obtain rfl : i = 0 := by omega
    rfl
  | b =>
    simp only [Word.nodes, B, List.getElem_tail, List.getElem_finRange]
    rfl

theorem labels_val {σ : ℤ → Word} {n k : ℤ} (hlo : start σ k ≤ n)
    (hhi : n < start σ (k + 1)) :
    (labels σ n).val = if σ k = .a then 0 else (n - start σ k).toNat + 1 := by
  rw [labels_get hlo hhi, Word.val_node]

theorem labels_start (σ : ℤ → Word) (k : ℤ) :
    (labels σ (start σ k)).val = 0 ∨ (labels σ (start σ k)).val = 1 := by
  have hlt := start_strictMono σ (show k < k+1 by omega)
  rw [labels_val le_rfl hlt]
  split <;> simp

theorem labels_last (σ : ℤ → Word) (k : ℤ) :
    (labels σ (start σ (k + 1) - 1)).val = 0 ∨
    (labels σ (start σ (k + 1) - 1)).val = 90 := by
  have hlt := start_strictMono σ (show k < k+1 by omega)
  rw [labels_val (k := k) (by omega) (by omega), start_succ]
  cases σ k <;> simp
  omega

theorem path_labels (σ : ℤ → Word) : Path (labels σ) := by
  intro n
  obtain ⟨k, ⟨hlo, hhi⟩, _⟩ := existsUnique_word σ n
  by_cases h : n + 1 = start σ (k + 1)
  · have hlast := labels_last σ k
    rw [← h, add_sub_cancel_right] at hlast
    rw [Follows, ite_eq_left hlast, h]
    exact labels_start σ (k+1)
  · have hn : start σ k ≤ n + 1 := by omega
    have hn' : n + 1 < start σ (k + 1) := by omega
    rw [Follows, labels_val hlo hhi, labels_val hn hn']
    rw [start_succ] at hn'
    cases he : σ k <;> rw [he] at hn' <;> simp at hn' ⊢
    split <;> omega

/-- Marked hit displacements depend only on the intervening words. -/
theorem start_translate (σ τ : ℤ → Word) (k m r : ℤ)
    (h : ∀ t : ℤ, min 0 r ≤ t → t < max 0 r → σ (k + t) = τ (m + t)) :
    start σ (k + r) - start σ k = start τ (m + r) - start τ m := by
  induction r using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hl := ih (fun t ht ht' => h t (by omega) (by omega))
    rw [← add_assoc k, ← add_assoc m, start_succ, start_succ,
      h i (by omega) (by omega)]
    omega
  | pred i ih =>
    have hl := ih (fun t ht ht' => h t (by omega) (by omega))
    have hp := start_succ σ (k + (-(i : ℤ) - 1))
    have hq := start_succ τ (m + (-(i : ℤ) - 1))
    rw [h (-(i : ℤ) - 1) (by omega) (by omega),
      show k + (-(i : ℤ) - 1) + 1 = k + -(i : ℤ) by omega] at hp
    rw [show m + (-(i : ℤ) - 1) + 1 = m + -(i : ℤ) by omega] at hq
    omega

theorem start_period {σ : ℤ → Word} {k : ℤ} (h : Function.Periodic σ k) (r : ℤ) :
    start σ (r + k) = start σ r + start σ k := by
  have hs := start_translate σ σ k 0 r (fun t _ _ => by
    rw [add_comm k, zero_add]; exact h t)
  rw [zero_add, start_zero, add_comm k] at hs
  omega

theorem labels_same_offset {σ τ : ℤ → Word} {n j k m : ℤ}
    (hlo : start σ k ≤ n) (hhi : n < start σ (k + 1)) (hw : σ k = τ m)
    (hoff : n - start σ k = j - start τ m) : labels σ n = labels τ j := by
  apply Fin.ext
  have hj : start τ m ≤ j := by omega
  have hj' : j < start τ (m+1) := by
    rw [start_succ, hw] at hhi
    rw [start_succ]
    omega
  rw [labels_val hlo hhi, labels_val hj hj', hw, hoff]

theorem periodic_labels {σ : ℤ → Word} {k : ℤ} (h : Function.Periodic σ k) :
    Function.Periodic (labels σ) (start σ k) := by
  intro n
  obtain ⟨r, ⟨hlo, hhi⟩, _⟩ := existsUnique_word σ n
  symm
  apply labels_same_offset hlo hhi (h r).symm
  rw [start_period h]
  omega

/-- The switch is made just before the zeroth marked word. -/
def splice (p q : ℤ → Node) (n : ℤ) : Node := if n < 0 then p n else q n

theorem path_splice (σ τ : ℤ → Word) : Path (splice (labels σ) (labels τ)) := by
  intro n
  unfold splice
  by_cases h : n + 1 < 0
  · rw [ite_eq_left (show n < 0 by omega), ite_eq_left h]
    exact path_labels σ n
  rw [ite_eq_right h]
  by_cases h' : n < 0
  · rw [ite_eq_left h']
    have hlast := labels_last σ (-1)
    have hfirst := labels_start τ 0
    rw [show (-1 : ℤ) + 1 = 0 by rfl, start_zero, show (0 : ℤ) - 1 = n by omega] at hlast
    rw [Follows, ite_eq_left hlast, show n + 1 = 0 by omega]
    rwa [start_zero] at hfirst
  · rw [ite_eq_right h']
    exact path_labels τ n

/-- Agreement through d words in each direction implies agreement through
d elementary hits from *every* hit of the middle word. -/
theorem labels_agree_between {σ τ : ℤ → Word} {k m : ℤ} {d ℓ : ℕ}
    (h : ∀ r : ℤ, -(d : ℤ) ≤ r → r ≤ d → σ (k+r) = τ (m+r))
    (hℓ : ℓ < (σ k).hits) (j : ℤ)
    (hlo : start σ k + ℓ - d ≤ j) (hhi : j ≤ start σ k + ℓ + d) :
    labels σ j = labels τ (j - start σ k + start τ m) := by
  obtain ⟨r, ⟨hr, hr'⟩, _⟩ := existsUnique_word σ j
  have h₁ : -(d : ℤ) ≤ r - k := by
    by_contra! hneg
    have := start_sub_le σ (show r + 1 ≤ k by omega)
    omega
  have h₂ : r - k ≤ d := by
    by_contra! hpos
    have hs := start_sub_le σ (show k + 1 ≤ r by omega)
    rw [start_succ] at hs
    omega
  have hw := h (r-k) h₁ h₂
  have hs := start_translate σ τ k m (r-k) (fun t ht ht' => h t (by omega) (by omega))
  rw [show k + (r-k) = r by omega] at hw hs
  apply labels_same_offset hr hr' hw
  omega

theorem labels_agree {σ : ℤ → Word} {P : Word} {k : ℤ} {d ℓ : ℕ}
    (h : ∀ r : ℤ, k - d ≤ r → r ≤ k + d → σ r = P)
    (hℓ : ℓ < P.hits) (j : ℤ)
    (hlo : start σ k + ℓ - d ≤ j) (hhi : j ≤ start σ k + ℓ + d) :
    labels σ j = labels (fun _ => P) (j - start σ k) := by
  simpa using labels_agree_between (τ := fun _ => P) (m := 0) (d := d) (k := k)
    (σ := σ) (ℓ := ℓ) (fun r hr hr' => h _ (by omega) (by omega))
    (by rw [h k (by omega) (by omega)]; exact hℓ) j hlo hhi

end Kirchhoff.Itinerary
