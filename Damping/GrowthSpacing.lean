module

public import Damping.GrowthNodeCount
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chronology of the marks

Gap estimates are stated for natural numbers, so they remain true
within one generation or across one shared boundary. The upper estimate
uses no regularity of the long waits beyond their monotonicity.
-/

noncomputable section

namespace Damping.Waits

open Finset

variable {g : ℕ → ℕ} {S H : ℕ → ℝ} {p : ℕ → ℕ} {W L : ℕ}

theorem generation_eq (hg : ∀ j, 0 < g j) {j s : ℕ}
    (hs : nodeStart g j ≤ s) (hs' : s < nodeStart g (j + 1)) :
    generation g hg s = j := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp (generation_mem hg s)
  rcases lt_trichotomy (generation g hg s) j with h | h | h
  · exact False.elim (hu.not_ge ((nodeStart_mono g h).trans hs))
  · exact h
  · exact False.elim (hs'.not_ge ((nodeStart_mono g h).trans hl))

theorem generation_mono (hg : ∀ j, 0 < g j) : Monotone (generation g hg) := by
  intro i k hik
  have hi := (mem_Ico.mp (generation_mem hg i)).1
  have hk := (mem_Ico.mp (generation_mem hg k)).2
  by_contra! h
  exact hk.not_ge (((nodeStart_mono g h).trans hi).trans hik)

theorem generation_succ_le (hg : ∀ j, 0 < g j) (s : ℕ) :
    generation g hg (s + 1) ≤ generation g hg s + 1 := by
  have hu := (mem_Ico.mp (generation_mem hg s)).2
  have heq := generation_eq hg (le_refl (nodeStart g (generation g hg s + 1)))
    (by rw [nodeStart_succ g (generation g hg s + 1)]; exact Nat.lt_add_of_pos_right (hg _))
  exact (generation_mono hg hu).trans_eq heq

theorem nodeStart_add (g : ℕ → ℕ) (j k : ℕ) :
    nodeStart g (j + k) = nodeStart g j + ∑ i ∈ range k, g (j + i) := by
  rw [nodeStart, nodeStart, Finset.sum_range_add]

theorem nodeStart_spacing (hL : ∀ j, L ≤ g j) (j k : ℕ) :
    nodeStart g j + k * L ≤ nodeStart g (j + k) := by
  rw [nodeStart_add]
  apply Nat.add_le_add_left
  simpa using (sum_le_sum (s := range k) (f := fun _ => L) (g := fun i => g (j + i))
    (fun i _ => hL (j + i)))

theorem generation_gap (hg : ∀ j, 0 < g j) (hL : ∀ j, L ≤ g j)
    (i k : ℕ) (hik : i ≤ k) :
    (generation g hg k - generation g hg i - 1) * L ≤ k - i := by
  have hi := (mem_Ico.mp (generation_mem hg i)).2
  have hk := (mem_Ico.mp (generation_mem hg k)).1
  by_cases h : generation g hg k ≤ generation g hg i + 1
  · rw [show generation g hg k - generation g hg i - 1 = 0 by omega, zero_mul]
    exact Nat.zero_le _
  have hsp := nodeStart_spacing hL (generation g hg i + 1)
    (generation g hg k - generation g hg i - 1)
  rw [show generation g hg i + 1 + (generation g hg k - generation g hg i - 1) =
      generation g hg k by omega] at hsp
  omega

/-- The index of the middle C_m. -/
def middle (S H : ℕ → ℝ) (p : ℕ → ℕ) (m : ℕ) : ℕ :=
  nodeStart (edgeSteps S H p) m

theorem middle_mono (S H : ℕ → ℝ) (p : ℕ → ℕ) : Monotone (middle S H p) :=
  nodeStart_mono _

theorem middle_succ (S H : ℕ → ℝ) (p : ℕ → ℕ) (m : ℕ) :
    middle S H p (m + 1) = middle S H p m + edgeSteps S H p m :=
  nodeStart_succ _ m

theorem middle_strictMono (S H : ℕ → ℝ) (p : ℕ → ℕ) : StrictMono (middle S H p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [middle_succ]
  exact Nat.lt_add_of_pos_right (by unfold edgeSteps; omega)

theorem middle_four (S H : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) :
    middle S H p (4 * j) = nodeStart (generationSteps S H p) j := by
  induction j with
  | zero => simp [middle, nodeStart]
  | succ j ih =>
    rw [Nat.mul_succ, nodeStart_succ, ← ih, middle, middle, nodeStart_add]
    rfl

/-- Chronological ownership of every step. The terminal middle of an
edge belongs to the following edge. -/
theorem nodeGen_of_edge (S H : ℕ → ℝ) (p : ℕ → ℕ) {m s : ℕ}
    (hs : middle S H p m ≤ s) (hs' : s < middle S H p (m + 1)) :
    nodeGen S H p s = m / 4 := by
  apply generation_eq
  · rw [← middle_four]
    exact (middle_mono S H p (by omega : 4 * (m / 4) ≤ m)).trans hs
  · rw [← middle_four]
    exact hs'.trans_le (middle_mono S H p (by omega))

theorem nodeGen_middle (S H : ℕ → ℝ) (p : ℕ → ℕ) (M : ℕ) :
    nodeGen S H p (middle S H p M) = M / 4 :=
  nodeGen_of_edge S H p le_rfl (middle_strictMono S H p (Nat.lt_succ_self M))

theorem nodeGen_mono (S H : ℕ → ℝ) (p : ℕ → ℕ) : Monotone (nodeGen S H p) :=
  generation_mono _

theorem nodeGen_step (S H : ℕ → ℝ) (p : ℕ → ℕ) (M s : ℕ)
    (hs : s ≤ middle S H p (M + 1)) :
    nodeGen S H p s ≤ nodeGen S H p (middle S H p M) + 1 := by
  have h := nodeGen_mono S H p hs
  rw [nodeGen_middle] at h
  rw [nodeGen_middle]
  omega

theorem nodeGen_gap (hS1 : ∀ j, 1 ≤ S j)
    (hS : Monotone S) (hH : Monotone H) (hSH : ∀ j, S j ≤ H j)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hL : (L : ℝ) ≤ 8 * S 0) (i k : ℕ) (hik : i ≤ k) :
    (nodeGen S H p k - nodeGen S H p i - 1) * L ≤ k - i := by
  refine generation_gap (generationSteps_pos S H p) (fun j => ?_) i k hik
  apply (Nat.cast_le (α := ℝ)).mp
  exact hL.trans ((mul_le_mul_of_nonneg_left (hS (Nat.zero_le j)) (by norm_num)).trans
    (generationSteps_bounds hS1 hS hH hSH hp j).1)

end Damping.Waits
