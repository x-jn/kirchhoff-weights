module

public import Damping.GrowthSpacing
public import Unified.StageSchedule
public import Weights.OldWindow

@[expose] public section

/-!
# Clipping the common chronological clock

The six short half stays and four flights cost at most 16 S_j.
The complete count is bounded by 24 H_(j+1). Both constants are
independent of the width W once S_0 ≥ W+1.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits
open Kirchhoff Kirchhoff.Cascade.Products Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Old
open Finset Real

variable {a R : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {W j s t : ℕ}

def layout (S H : ℕ → ℝ) (p : ℕ → ℕ) : Layout :=
  { start := fun j => middle S H p (4*j)
    before := fun j => middle S H p (4*j) + p (4*j)
    after := fun j => middle S H p (4*j+3) + p (4*j+3) + 1 }

theorem short_incoming (S H : ℕ → ℝ) (j : ℕ) {i : ℕ} (hi : 0 < i) (hi' : i < 4) :
    incoming S H (4*j+i) = ⌈S j⌉₊ := by
  rw [incoming, markWait, ite_eq_right (by omega), show (4*j+i)/4=j by omega]

theorem middle_size (S H : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) :
    (layout S H p).after j = (layout S H p).before j +
      (3*⌈S j⌉₊ + p (4*j+1) + p (4*j+2) + p (4*j+3) + 4) := by
  have h₁ := short_incoming S H j (i := 1) (by decide) (by decide)
  have h₂ := short_incoming S H j (i := 2) (by decide) (by decide)
  have h₃ := short_incoming S H j (i := 3) (by decide) (by decide)
  have e₀ := middle_succ S H p (4*j)
  have e₁ := middle_succ S H p (4*j+1)
  have e₂ := middle_succ S H p (4*j+2)
  rw [edgeSteps, h₁] at e₀
  rw [edgeSteps, h₂] at e₁
  rw [edgeSteps, h₃] at e₂
  change middle S H p (4*j+2) = _ at e₁
  change middle S H p (4*j+3) = _ at e₂
  dsimp only [layout]
  omega

theorem layout_ordered (S H : ℕ → ℝ) (p : ℕ → ℕ) : (layout S H p).Ordered := by
  intro j
  have h := middle_size S H p j
  refine ⟨Nat.le_add_right .., by omega, ?_⟩
  dsimp only [layout]
  rw [show 4*(j+1) = 4*j+3+1 by omega, middle_succ S H p (4*j+3), edgeSteps]
  omega

theorem middle_cost (hw : Schedule a R U S H)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (j : ℕ) :
    (((layout S H p).after j-(layout S H p).before j : ℕ) : ℝ) ≤ 16*S j := by
  apply number_short (hW.trans (hw.Smono (Nat.zero_le _)))
  have h (i : ℕ) (ha : 0 < i) (hb : i < 4) : p (4*j+i) ≤ ⌈S j⌉₊ + W := by
    rw [← short_incoming S H j ha hb]
    exact (hp _).2
  have h₁ := h 1 (by decide) (by decide)
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  have he := middle_size S H p j
  omega

theorem edge_count (hw : Schedule a R U S H)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (j : ℕ) {i : ℕ} (hi : i ∈ range 4) :
    (edgeSteps S H p (4*j+i) : ℝ) ≤ 6*H (j+1) := by
  have h := mem_range.mp hi
  have h₁ := (incoming_bounds hw.Sle hw.Smono hw.Hmono hw.upper
    (m := 4*j+i) (j := j) (by omega) (by omega)).2
  have h₂ := (incoming_bounds hw.Sle hw.Smono hw.Hmono hw.upper
    (m := 4*j+i+1) (j := j) (by omega) (by omega)).2
  have h₃ : (p (4*j+i) : ℝ) ≤ (incoming S H (4*j+i) : ℝ) + W := by
    exact_mod_cast (hp (4*j+i)).2
  have h₄ := hW.trans ((hw.Smono (Nat.zero_le (j+1))).trans (hw.upper _))
  unfold edgeSteps
  push_cast
  linarith only [h₁,h₂,h₃,h₄,hw.Hle (j+1)]

theorem generation_count_uniform (hw : Schedule a R U S H)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (F : Finset ℕ) (j : ℕ) :
    ((F.filter (fun s => nodeGen S H p s = j)).card : ℝ) ≤ 24*H (j+1) := by
  refine (Nat.cast_le.mpr (generation_count (generationSteps_pos S H p) F j)).trans ?_
  rw [generationSteps, Nat.cast_sum]
  refine (sum_le_sum (g := fun _ => 6*H (j+1))
    (fun _ hi => edge_count hw hp hW j hi)).trans_eq ?_
  simp
  ring

theorem nodeGen_interval (hs : (layout S H p).start j ≤ s)
    (ht : s < (layout S H p).start (j+1)) : nodeGen S H p s = j := by
  dsimp only [layout] at hs ht
  rw [middle_four] at hs ht
  exact generation_eq (generationSteps_pos S H p) hs ht

theorem nodeGen_bounds (S H : ℕ → ℝ) (p : ℕ → ℕ) (s : ℕ) :
    (layout S H p).start (nodeGen S H p s) ≤ s ∧
      s < (layout S H p).start (nodeGen S H p s + 1) := by
  dsimp only [layout]
  rw [middle_four, middle_four]
  exact mem_Ico.mp (generation_mem (generationSteps_pos S H p) s)

theorem nodeGen_lower (hstart : middle S H p (4*j) ≤ s) : j ≤ nodeGen S H p s := by
  have h := nodeGen_mono S H p hstart
  rw [nodeGen_middle, show 4*j/4=j by omega] at h
  exact h

theorem nodeGen_upper (hend : s < middle S H p (4*j)) : nodeGen S H p s < j := by
  have h := (nodeGen_bounds S H p s).1.trans_lt hend
  have hmul : 4 * nodeGen S H p s < 4 * j := (middle_strictMono S H p).lt_iff_lt.mp h
  omega

theorem first_index (S H : ℕ → ℝ) (p : ℕ → ℕ) (hst : s ≤ t) :
    first (layout S H p) s t (nodeGen S H p s) 0 = s := by
  rw [first, Nat.add_zero, clip, max_eq_left (nodeGen_bounds S H p s).1, min_eq_right hst]

theorem last_index (S H : ℕ → ℝ) (p : ℕ → ℕ) (hst : s ≤ t) :
    first (layout S H p) s t (nodeGen S H p s) (nodeGen S H p t - nodeGen S H p s+1) = t := by
  rw [first, ← Nat.add_assoc, Nat.add_sub_of_le (nodeGen_mono S H p hst), clip]
  exact min_eq_left ((nodeGen_bounds S H p t).2.le.trans (le_max_right _ _))

end Damping.Transfer
