module

public import Weights.OldGeneration
public import Weights.StageWeightClock

@[expose] public section

/-!
# Exact location of the long returns on the chronological clock

There are six short half stays and four flights in a whole generation.
Intersecting with an arbitrary closed interval of nodes can only shorten
that middle portion. The end of a generation includes the incoming long
half of the next mark.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open StageWeight (Waits Clock steps wait mark gen short)
open Finset Real

variable {a R : ℝ} {H : ℕ → ℝ} {extra : ℕ → ℕ} {s t j k W : ℕ}

/-- Absolute positions of the four cuts delimiting the long portions
and the intervening block in each generation. -/
structure Layout where
  start : ℕ → ℕ
  before : ℕ → ℕ
  after : ℕ → ℕ

def clockLayout (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) : Layout :=
  { start := fun j => mark (steps a R H extra) (4*j)
    before := fun j => mark (steps a R H extra) (4*j) + ⌈H j⌉₊ + extra (4*j)
    after := fun j => mark (steps a R H extra) (4*j+3) +
      ⌈short a R j⌉₊ + extra (4*j+3) + 1 }

namespace Layout

def Ordered (L : Layout) : Prop :=
  ∀ j, L.start j ≤ L.before j ∧ L.before j ≤ L.after j ∧ L.after j ≤ L.start (j+1)

end Layout

theorem before_position (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) (j : ℕ) :
    (clockLayout a R H extra).after j =
      (clockLayout a R H extra).before j +
      (6 * ⌈short a R j⌉₊ + extra (4*j+1) + extra (4*j+2) + extra (4*j+3) + 4) := by
  have h0 : wait a R H (4*j) = H j := by
    rw [wait, ite_eq_left (by omega), show 4*j/4=j by omega]
  have h1 : wait a R H (4*j+1) = short a R j := by
    rw [wait, ite_eq_right (by omega), show (4*j+1)/4=j by omega]
  have h2 : wait a R H (4*j+2) = short a R j := by
    rw [wait, ite_eq_right (by omega), show (4*j+2)/4=j by omega]
  have h3 : wait a R H (4*j+3) = short a R j := by
    rw [wait, ite_eq_right (by omega), show (4*j+3)/4=j by omega]
  let L := steps a R H extra
  have e0 : L (4*j) = ⌈H j⌉₊ + extra (4*j) + 1 + ⌈short a R j⌉₊ := by
    unfold L
    rw [steps, h0, h1]
  have e1 : L (4*j+1) = ⌈short a R j⌉₊ + extra (4*j+1) + 1 + ⌈short a R j⌉₊ := by
    unfold L
    rw [steps, h1, h2]
  have e2 : L (4*j+2) = ⌈short a R j⌉₊ + extra (4*j+2) + 1 + ⌈short a R j⌉₊ := by
    unfold L
    rw [steps, h2, h3]
  have a0 := StageWeight.mark_succ L (4*j)
  have a1 := StageWeight.mark_succ L (4*j+1)
  have a2 := StageWeight.mark_succ L (4*j+2)
  change mark L (4*j+2) = mark L (4*j+1) + L (4*j+1) at a1
  change mark L (4*j+3) = mark L (4*j+2) + L (4*j+2) at a2
  dsimp only [clockLayout]
  change mark L (4*j+3) + _ + _ + 1 = mark L (4*j) + _ + _ + _
  omega

theorem after_position (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) (j : ℕ) :
    (clockLayout a R H extra).start (j+1) =
      (clockLayout a R H extra).after j + ⌈H (j+1)⌉₊ := by
  have h3 : wait a R H (4*j+3) = short a R j := by
    rw [wait, ite_eq_right (by omega), show (4*j+3)/4=j by omega]
  have h4 : wait a R H (4*j+3+1) = H (j+1) := by
    rw [wait, ite_eq_left (by omega), show (4*j+3+1)/4=j+1 by omega]
  dsimp only [clockLayout]
  rw [show 4*(j+1) = 4*j+3+1 by omega, StageWeight.mark_succ, steps, h3, h4]
  omega

theorem clock_ordered (a R : ℝ) (H : ℕ → ℝ) (extra : ℕ → ℕ) :
    (clockLayout a R H extra).Ordered := by
  intro j
  have h := before_position a R H extra j
  have h' := after_position a R H extra j
  refine ⟨?_, by omega, by omega⟩
  dsimp only [clockLayout]
  omega

theorem middle_count (h : Waits a R H) (hW : (W:ℝ)+1 ≤ √R)
    (hx : ∀ i, extra i ≤ W) (j : ℕ) :
    (((clockLayout a R H extra).after j - (clockLayout a R H extra).before j : ℕ) : ℝ)
      ≤ 16 * short a R j := by
  apply number_short (hW.trans (h.short_ge j))
  have hh := before_position a R H extra j
  have h₁ := hx (4*j+1)
  have h₂ := hx (4*j+2)
  have h₃ := hx (4*j+3)
  omega

theorem clock_start_le {L : ℕ → ℕ} (h : Clock a R H L) (s : ℕ) :
    mark L (4*gen L s) ≤ s :=
  (h.strictMono.monotone (show 4*gen L s ≤ StageWeight.edge L s by unfold gen; omega)).trans
    (StageWeight.Clock.mark_le L s)

theorem clock_before_next {L : ℕ → ℕ} (h : Clock a R H L) (s : ℕ) :
    s < mark L (4*(gen L s + 1)) :=
  (h.before_next s).trans_le
    (h.strictMono.monotone (show StageWeight.edge L s + 1 ≤ 4*(gen L s + 1) by
      unfold gen; omega))

theorem clock_gen_of_bounds {L : ℕ → ℕ} (h : Clock a R H L)
    (hl : mark L (4*j) ≤ s) (hu : s < mark L (4*(j+1))) : gen L s = j := by
  have he := h.le_edge hl
  have hh := h.strictMono.lt_iff_lt.mp ((StageWeight.Clock.mark_le L s).trans_lt hu)
  unfold gen
  omega

/-- Clip an absolute node index to the interval [s,t]. -/
def clip (s t k : ℕ) : ℕ := min t (max s k)

theorem clip_mono (s t : ℕ) : Monotone (clip s t) := by
  intro i j hij
  unfold clip
  omega

theorem clip_gap {i j : ℕ} (s t : ℕ) (hij : i ≤ j) :
    clip s t j - clip s t i ≤ j-i := by unfold clip; omega

theorem clip_between (hst : s ≤ t) (k : ℕ) : s ≤ clip s t k ∧ clip s t k ≤ t := by
  unfold clip
  omega

theorem clip_interval {i j : ℕ} (hl : clip s t i ≤ k) (hr : k < clip s t j) :
    i ≤ k ∧ k < j := by unfold clip at *; omega

theorem clip_count {i j : ℕ} (hk : k < clip s t j - clip s t i) :
    s ≤ clip s t i+k ∧ clip s t i+k < t ∧
    i ≤ clip s t i+k ∧ clip s t i+k < j ∧
    clip s t j - clip s t i - 1 - k ≤ j - 1 - (clip s t i+k) ∧
    k ≤ clip s t i+k-i := by
  unfold clip at *
  omega

end Kirchhoff.Weights.Old
