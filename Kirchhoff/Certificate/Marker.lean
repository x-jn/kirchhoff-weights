module

public import Kirchhoff.Certificate.Nodes
public import Kirchhoff.Dynamics.WordPath

@[expose] public section

/-!
# Recognizing a path from one section marker

The boxes may overlap. Nevertheless the inequality on the absolute value
of the high position isolates row 46. From this one binary observation at
each hit one can recover the entire sequence of labels, including the
beginnings of words on both sides of the marked origin.
-/

namespace Kirchhoff.Itinerary

/-- Row 46 occurs exactly 45 hits after the start of each long word. -/
theorem marker_iff (σ : ℤ → Word) (n : ℤ) :
    (labels σ n).val = 46 ↔ ∃ k, σ k = .b ∧ n = start σ k + 45 := by
  constructor
  · intro hm
    obtain ⟨k, ⟨hl, hr⟩, _⟩ := existsUnique_word σ n
    rw [labels_val hl hr] at hm
    cases hk : σ k with
    | a => simp [hk] at hm
    | b =>
      simp only [hk, reduceCtorEq, ite_false] at hm
      exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    have hl : start σ k ≤ start σ k + 45 := by omega
    have hr : start σ k + 45 < start σ (k + 1) := by
      rw [start_succ, hk, Word.hits_b]
      omega
    rw [labels_val hl hr, hk]
    simp

theorem marker_forward (σ : ℤ → Word) (k : ℤ) :
    (labels σ (start σ k + 45)).val = 46 ↔ σ k = .b := by
  rw [marker_iff]
  constructor
  · rintro ⟨j, hj, he⟩
    have hk : k = j := (start_strictMono σ).injective (by omega)
    exact hk.symm ▸ hj
  · exact fun h => ⟨k, h, rfl⟩

theorem marker_backward (σ : ℤ → Word) (k : ℤ) :
    (labels σ (start σ k - 45)).val = 46 ↔ σ (k - 1) = .b := by
  rw [marker_iff]
  constructor
  · rintro ⟨j, hj, he⟩
    have hs := start_succ σ j
    rw [hj, Word.hits_b] at hs
    have hk : k = j + 1 := (start_strictMono σ).injective (by omega)
    rwa [hk, add_sub_cancel_right]
  · intro h
    have hs := start_succ σ (k - 1)
    rw [sub_add_cancel, h, Word.hits_b] at hs
    exact ⟨k - 1, h, by omega⟩

private theorem eq_of_same_b {P Q : Word} (h : P = .b ↔ Q = .b) : P = Q := by
  cases P <;> cases Q <;> simp_all

/-- With any two beginnings chosen as origins, the marker observations
determine the entire word code in both directions. -/
theorem words_eq_of_shifted_markers (σ τ : ℤ → Word) (k j : ℤ)
    (h : ∀ n : ℤ, (labels σ (start σ k + n)).val = 46 ↔
      (labels τ (start τ j + n)).val = 46) (m : ℤ) :
    σ (k + m) = τ (j + m) := by
  let P (r : ℤ) := start σ (k + r) - start σ k = start τ (j + r) - start τ j
  have matching (r : ℤ) (hr : P r) (a : ℤ) :
      (labels σ (start σ (k + r) + a)).val = 46 ↔
      (labels τ (start τ (j + r) + a)).val = 46 := by
    unfold P at hr
    have hh := h (start σ (k + r) - start σ k + a)
    rwa [show start σ k + (start σ (k + r) - start σ k + a) =
        start σ (k + r) + a by omega,
      show start τ j + (start σ (k + r) - start σ k + a) =
        start τ (j + r) + a by omega] at hh
  have same (r : ℤ) (hr : P r) : σ (k + r) = τ (j + r) := by
    apply eq_of_same_b
    rw [← marker_forward, ← marker_forward]
    exact matching r hr 45
  apply same
  induction m using Int.induction_on with
  | zero => simp [P]
  | succ r hr =>
    have hstep := same _ hr
    unfold P at hr ⊢
    rw [← add_assoc k, ← add_assoc j, start_succ, start_succ, hstep]
    omega
  | pred r hr =>
    have hback := matching _ hr (-45)
    rw [← sub_eq_add_neg _ (45 : ℤ), ← sub_eq_add_neg _ (45 : ℤ),
      marker_backward, marker_backward] at hback
    have hs := start_succ σ (k + (-(r : ℤ) - 1))
    have ht := start_succ τ (j + (-(r : ℤ) - 1))
    rw [← add_sub_assoc, sub_add_cancel, eq_of_same_b hback] at hs
    rw [← add_sub_assoc, sub_add_cancel] at ht
    unfold P at hr ⊢
    rw [← add_sub_assoc, ← add_sub_assoc j]
    omega

theorem word_eq_of_markers (σ τ : ℤ → Word)
    (h : ∀ n : ℤ, (labels σ n).val = 46 ↔ (labels τ n).val = 46) : σ = τ := by
  funext n
  simpa using words_eq_of_shifted_markers σ τ 0 0 (by simpa using h) n

variable {p q : ℤ → Node}

private theorem forward_label (hp : Path p) (n : ℤ) (d : ℕ)
    (hl : 0 < (p n).val) (hr : (p n).val + d ≤ 90) :
    (p (n + d)).val = (p n).val + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ih (by omega)
    have f := hp (n + d)
    have ht : ¬ ((p (n + d)).val = 0 ∨ (p (n + d)).val = 90) := by omega
    rw [Follows, ite_eq_right ht] at f
    rw [Nat.cast_succ, ← add_assoc, f, h]
    rfl

private theorem backward_label (hp : Path p) (n : ℤ) (d : ℕ)
    (hl : d < (p n).val) : (p (n - d)).val + d = (p n).val := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ih (by omega)
    have f := hp (n - (d + 1 : ℕ))
    rw [show n - ((d + 1 : ℕ) : ℤ) + 1 = n - d by omega] at f
    unfold Follows at f
    split at f <;> omega

/-- Given one nonzero label, move to any other label in the same visit to B. -/
theorem Path.in_long_word (hp : Path p) {n : ℤ} (hl : 0 < (p n).val)
    (j : ℕ) (hj : 0 < j) (hj' : j ≤ 90) :
    (p (n + j - (p n).val)).val = j := by
  by_cases h : (p n).val ≤ j
  · have hh := forward_label hp n (j - (p n).val) hl (by omega)
    rw [show n + j - (p n).val = n + ((j - (p n).val : ℕ) : ℤ) by omega]
    omega
  · have hh := backward_label hp n ((p n).val - j) (by omega)
    rw [show n + j - (p n).val = n - (((p n).val - j : ℕ) : ℤ) by omega]
    omega

/-- The 46-marker at the corresponding offset characterizes any nonzero
label without assuming that the time origin is at a word boundary. -/
theorem Path.label_iff_marker (hp : Path p) (n : ℤ) (j : ℕ)
    (hj : 0 < j) (hj' : j ≤ 90) :
    (p n).val = j ↔ (p (n + 46 - j)).val = 46 := by
  constructor
  · intro he
    have hm := hp.in_long_word (n := n) (by omega) 46 (by decide) (by decide)
    rw [he] at hm
    exact hm
  · intro hm
    have hf := hp.in_long_word (n := n + 46 - j) (by omega) j hj hj'
    rw [hm, show n + 46 - j + j - ((46 : ℕ) : ℤ) = n by omega] at hf
    exact hf

theorem path_eq_of_markers (hp : Path p) (hq : Path q)
    (h : ∀ n, (p n).val = 46 ↔ (q n).val = 46) : p = q := by
  funext n
  apply Fin.ext
  by_cases hq' : 0 < (q n).val
  · apply (hp.label_iff_marker n (q n).val hq' (by omega)).mpr
    exact (h _).mpr ((hq.label_iff_marker n _ hq' (by omega)).mp rfl)
  by_cases hp' : 0 < (p n).val
  · symm
    apply (hq.label_iff_marker n (p n).val hp' (by omega)).mpr
    exact (h _).mp ((hp.label_iff_marker n _ hp' (by omega)).mp rfl)
  omega

/-- The positions alone suffice, even with an independent sign choice at
every hit. The high velocities are used only for box membership. -/
theorem path_eq_of_abs_positions (hp : Path p) (hq : Path q)
    {y v Y V : ℤ → ℝ}
    (ha : ∀ n, Certificate.Section.InBox (p n) true (y n) (v n))
    (hb : ∀ n, Certificate.Section.InBox (q n) true (Y n) (V n))
    (he : ∀ n, |y n| = |Y n|) : p = q := by
  apply path_eq_of_markers hp hq
  intro n
  rw [← (ha n).marker, ← (hb n).marker, he n]

theorem word_eq_of_abs_positions (σ τ : ℤ → Word)
    {y v Y V : ℤ → ℝ}
    (ha : ∀ n, Certificate.Section.InBox (labels σ n) true (y n) (v n))
    (hb : ∀ n, Certificate.Section.InBox (labels τ n) true (Y n) (V n))
    (he : ∀ n, |y n| = |Y n|) : σ = τ := by
  apply word_eq_of_markers
  intro n
  rw [← (ha n).marker, ← (hb n).marker, he n]

end Kirchhoff.Itinerary
