module

public import Weights.PhaseAtoms

@[expose] public section

/-!
# A single signed divisor sequence for actual returns

The placement rule is chronological. It reverses the sample index on
an outgoing half. It assigns one on central flights. Empty half-stays
cause no ambiguity, even when adjacent cuts coincide.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products

variable {S H : ℕ → ℝ} {e : ℕ → ℕ} {a b j k m : ℕ} {f : ℕ → ℕ → ℝ}

def blockLength (S H : ℕ → ℝ) (e : ℕ → ℕ) (j : ℕ) :=
  halfEnd S H e j - halfCut S H e j

def onReturn (S H : ℕ → ℝ) (e : ℕ → ℕ) (j k : ℕ) : Prop :=
  halfCut S H e j ≤ k ∧ k < halfEnd S H e j

def depth (S H : ℕ → ℝ) (e : ℕ → ℕ) (j k : ℕ) :=
  if j%2 = 0 then halfEnd S H e j - (k+1) else k - halfCut S H e j

@[simp] theorem halfEnd_even (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    halfEnd S H e (2*m) = outCut S H e m := by
  rw [halfEnd,ite_eq_left (show 2*m%2 = 0 by omega),show 2*m/2=m by omega]

theorem halfEnd_odd (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    halfEnd S H e (2*m+1) = middle S H e (m+1) := by
  rw [halfEnd,ite_eq_right (show (2*m+1)%2 ≠ 0 by omega),
    show 2*m+1+1 = 2*(m+1) by omega,halfCut_even]

theorem blockLength_even (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    blockLength S H e (2*m) = outgoing S H e m := by
  rw [blockLength,halfEnd_even,halfCut_even,outCut,outgoing]
  omega

theorem blockLength_odd (S H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    blockLength S H e (2*m+1) = minimum S H (m+1) := by
  rw [blockLength,halfEnd_odd,halfCut_odd,middle_next,Nat.add_sub_cancel_left]

theorem block_order (S H : ℕ → ℝ) (e : ℕ → ℕ) (j : ℕ) :
    halfCut S H e j ≤ halfEnd S H e j ∧
    halfEnd S H e j ≤ halfCut S H e (j+1) := by
  obtain ⟨m,hm⟩ : ∃ m, j = 2*m ∨ j = 2*m+1 := ⟨j/2,by omega⟩
  rcases hm with rfl|rfl
  · rw [halfCut_even,halfEnd_even,halfCut_odd,inCut_next]
    exact ⟨middle_le_out ..,Nat.le_succ _⟩
  · rw [halfEnd_odd,halfCut_odd,show 2*m+1+1 = 2*(m+1) by omega,halfCut_even]
    exact ⟨in_le_middle ..,le_rfl⟩

theorem block_end (S H : ℕ → ℝ) (e : ℕ → ℕ) (j : ℕ) :
    halfCut S H e j + blockLength S H e j = halfEnd S H e j :=
  Nat.add_sub_of_le (block_order S H e j).1

theorem onReturn.extent (h : onReturn S H e j k) :
    halfCut S H e j ≤ k ∧ k < halfCut S H e (j+1) :=
  ⟨h.1,h.2.trans_le (block_order ..).2⟩

theorem onReturn.inside (h : onReturn S H e j k)
    (ha : halfCut S H e a ≤ k) (hb : k < halfCut S H e b) : a ≤ j ∧ j < b := by
  obtain ⟨hl,hu⟩ := h.extent
  exact ⟨Nat.le_of_not_gt fun hj =>
    hu.not_ge ((halfCut_mono S H e (Nat.succ_le_of_lt hj)).trans ha),
    lt_of_not_ge fun hj => hb.not_ge ((halfCut_mono S H e hj).trans hl)⟩

theorem onReturn.unique (h : onReturn S H e a k) (h' : onReturn S H e b k) : a = b :=
  le_antisymm (h'.inside h.extent.1 h.extent.2).1 (h.inside h'.extent.1 h'.extent.2).1

theorem onReturn.not_flight (h : onReturn S H e j k) (m : ℕ) : k ≠ outCut S H e m := by
  intro hk
  subst k
  have hl : halfCut S H e (2*m) ≤ outCut S H e m := by
    rw [halfCut_even]
    exact middle_le_out ..
  have hu : outCut S H e m < halfCut S H e (2*m+1) := by
    rw [halfCut_odd,inCut_next]
    exact Nat.lt_add_one _
  have he : j = 2*m := by have := h.inside hl hu; omega
  have := h.2
  rw [he,halfEnd_even] at this
  exact (lt_irrefl _ this).elim

theorem in_stay_half (h : inStay S H e m k) :
    ∃ j, onReturn S H e j k ∧ halfMark j = m := by
  rcases le_or_gt (middle S H e m) k with hk|hk
  · refine ⟨2*m,?_,by unfold halfMark; omega⟩
    rw [onReturn,halfCut_even,halfEnd_even]
    exact ⟨hk,h.2⟩
  cases m with
  | zero => simp at hk
  | succ m =>
    refine ⟨2*m+1,?_,by unfold halfMark; omega⟩
    rw [onReturn,halfCut_odd,halfEnd_odd]
    exact ⟨h.1,hk⟩

open scoped Classical in
def place (S H : ℕ → ℝ) (e : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) :=
  if h : ∃ j, onReturn S H e j k then
    f h.choose (depth S H e h.choose k)
  else 1

theorem place_at (f : ℕ → ℕ → ℝ) (h : onReturn S H e j k) :
    place S H e f k = f j (depth S H e j k) := by
  have he : ∃ b, onReturn S H e b k := ⟨j,h⟩
  rw [place,dite_eq_left he,he.choose_spec.unique h]

theorem place_flight (S H : ℕ → ℝ) (e : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    place S H e f (outCut S H e m) = 1 := by
  rw [place,dite_eq_right]
  rintro ⟨j,h⟩
  exact h.not_flight m rfl

theorem place_one (S H : ℕ → ℝ) (e : ℕ → ℕ) (h : ∀ j k, 1 ≤ |f j k|) (k : ℕ) :
    1 ≤ |place S H e f k| := by
  unfold place
  split
  · exact h ..
  simp

theorem place_constant (h : ∀ k, f j k = 1)
    (hl : halfCut S H e j ≤ k) (hu : k < halfCut S H e (j+1)) :
    place S H e f k = 1 := by
  unfold place
  split
  next he =>
    have hx := he.choose_spec.inside hl hu
    rw [show he.choose = j by omega,h]
  next => rfl

end Kirchhoff.Weights.Phase
