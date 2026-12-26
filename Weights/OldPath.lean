module

public import Weights.OldClock
public import Weights.OldCost

@[expose] public section

/-!
# Extracting arbitrary subpaths on the actual clock

The long references are read at the slow parameter of a node, including
flights and short stays. They approximate returns only in the pertinent
long half. All assumptions concern single coefficients and durations.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.Products Gevrey.Averaging
open Finset Real Period

variable {M r S : ℝ} {j k s t n : ℕ}

theorem Period.Close.mono {p q : Period} {δ δ' : ℝ} (h : Close p q δ)
    (hle : δ ≤ δ') : Close p q δ' :=
  ⟨h.1.trans hle, fun u hu => (h.2 u hu).trans hle⟩

theorem Period.Close.symm {p q : Period} {δ : ℝ} (h : Close p q δ) : Close q p δ := by
  exact ⟨by rw [abs_sub_comm]; exact h.1, fun u hu => by rw [abs_sub_comm]; exact h.2 u hu⟩

theorem Period.Close.trans {p q w : Period} {δ ε : ℝ} (h : Close p q δ)
    (h' : Close q w ε) : Close p w (δ + ε) :=
  ⟨(abs_sub_le _ q.duration _).trans (add_le_add h.1 h'.1),
    fun u hu => (abs_sub_le _ (q.curve u) _).trans (add_le_add (h.2 u hu) (h'.2 u hu))⟩

/-- Data indexed by absolute nodes. Each incoming reference is expressed
in the unit of the generation containing the incoming half. -/
structure Data where
  arc : ℕ → Period
  outOrbit : ℕ → ℕ → Period
  inOrbit : ℕ → ℕ → Period
  b : ℕ → ℝ
  e : ℕ → ℝ

namespace Data

/-- The sum of e may include parameter jumps across a middle, charged to
the preceding step. There are no modal transfer estimates among the data. -/
structure Fits (D : Data) (L : Layout) (M r : ℝ) (s t : ℕ) : Prop where
  actual : ∀ k, s ≤ k → k < t → Valid M (D.arc k)
  nonneg : ∀ k, s ≤ k → k < t → 0 ≤ D.e k
  outValid : ∀ j k, s ≤ k → k ≤ t → Valid M (D.outOrbit j k)
  inValid : ∀ j k, s ≤ k → k ≤ t → Valid M (D.inOrbit j k)
  outMean : ∀ j k, s ≤ k → k ≤ t → (D.outOrbit j k).meanValue = D.b k
  inMean : ∀ j k, s ≤ k → k ≤ t → (D.inOrbit j k).meanValue = D.b k
  outMove : ∀ j k, s ≤ k → k < t → Close (D.outOrbit j (k+1)) (D.outOrbit j k) (D.e k)
  inMove : ∀ j k, s ≤ k → k < t → Close (D.inOrbit j (k+1)) (D.inOrbit j k) (D.e k)
  outNear : ∀ j k, s ≤ k → k < t → L.start j ≤ k → k < L.before j →
    Close (D.arc k) (D.outOrbit j k) (M*r^(L.before j-1-k) + D.e k)
  inNear : ∀ j k, s ≤ k → k < t → L.after j ≤ k → k < L.start (j+1) →
    Close (D.arc k) (D.inOrbit j k) (M*r^(k-L.after j) + D.e k)

variable {D : Data} {L : Layout}

theorem Fits.mean (h : D.Fits L M r s t) (h₁ : s ≤ k) (h₂ : k ≤ t) :
    Admissible M (D.b k) := by
  rw [← h.outMean 0 k h₁ h₂]
  exact (h.outValid 0 k h₁ h₂).2.mean_bounds

theorem Fits.bChange (h : D.Fits L M r s t) (h₁ : s ≤ k) (h₂ : k < t) :
    |D.b (k+1) - D.b k| ≤ D.e k := by
  have h₁' := h₁.trans (Nat.le_succ _)
  rw [← h.outMean 0 k h₁ h₂.le, ← h.outMean 0 (k+1) h₁' h₂]
  exact (h.outMove 0 k h₁ h₂).mean_sub (h.outValid _ _ h₁' h₂)
    (h.outValid _ _ h₁ h₂.le)

def slice (D : Data) (L : Layout) (s t j : ℕ) : Generation :=
  let i := clip s t (L.start j)
  let v := clip s t (L.before j)
  let w := clip s t (L.after j)
  let z := clip s t (L.start (j+1))
  { left := v-i
    middle := w-v
    right := z-w
    arc := fun k => D.arc (i+k)
    firstOrbit := fun k => D.outOrbit j (i+k)
    lastOrbit := fun k => D.inOrbit j (w+k)
    b := fun k => D.b (i+k)
    e := fun k => D.e (i+k) }

theorem slice_cut (D : Data) (hL : L.Ordered) (s t j : ℕ) :
    clip s t (L.start j) + (D.slice L s t j).cut = clip s t (L.after j) := by
  have h₁ := clip_mono s t (hL j).1
  have h₂ := clip_mono s t (hL j).2.1
  dsimp only [Generation.cut, slice]
  omega

theorem slice_length (D : Data) (hL : L.Ordered) (s t j : ℕ) :
    clip s t (L.start j) + (D.slice L s t j).length = clip s t (L.start (j+1)) := by
  have h₃ := clip_mono s t (hL j).2.2
  rw [Generation.length, ← Nat.add_assoc, D.slice_cut hL]
  dsimp only [slice]
  omega

theorem Fits.left (h : D.Fits L M r s t)
    (hst : s ≤ t) (hL : L.Ordered) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    let g := D.slice L s t j
    g.Follows M r 0 g.left g.firstOrbit := by
  have h₁ := clip_mono s t (hL j).1
  have h₂ := (clip_between hst (L.start j)).1
  have h₃ := (clip_between hst (L.before j)).2
  dsimp only
  constructor
  · intro k hk
    dsimp only [slice] at hk ⊢
    exact h.outValid j _ (by omega) (by omega)
  · intro k hk
    dsimp only [slice] at hk ⊢
    rw [Nat.zero_add]
    exact h.outMean j _ (by omega) (by omega)
  · intro k hk
    dsimp only [slice] at hk ⊢
    obtain ⟨ha,hb,hc,hd,he,_⟩ := clip_count hk
    rw [Nat.zero_add]
    exact (h.outNear j _ ha hb hc hd).mono
      (add_le_add (mul_le_mul_of_nonneg_left (fade_bound hr hr' (.inr he)) hM) le_rfl)
  · intro k hk
    dsimp only [slice] at hk ⊢
    rw [Nat.zero_add, ← Nat.add_assoc]
    exact h.outMove _ _ (by omega) (by omega)

theorem Fits.right (h : D.Fits L M r s t)
    (hst : s ≤ t) (hL : L.Ordered) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    let g := D.slice L s t j
    g.Follows M r g.cut g.right g.lastOrbit := by
  have h₁ := clip_mono s t (hL j).2.2
  have h₂ := (clip_between hst (L.after j)).1
  have h₃ := (clip_between hst (L.start (j+1))).2
  have hf (k : ℕ) : clip s t (L.start j) + ((D.slice L s t j).cut+k) =
      clip s t (L.after j)+k := by rw [← Nat.add_assoc, D.slice_cut hL]
  dsimp only
  constructor
  · intro k hk
    dsimp only [slice] at hk ⊢
    exact h.inValid j _ (by omega) (by omega)
  · intro k hk
    change _ = D.b (clip s t (L.start j) + ((D.slice L s t j).cut+k))
    rw [hf]
    dsimp only [slice] at hk ⊢
    exact h.inMean j _ (by omega) (by omega)
  · intro k hk
    change Close (D.arc (clip s t (L.start j) + ((D.slice L s t j).cut+k))) _
      (_ + D.e (clip s t (L.start j) + ((D.slice L s t j).cut+k)))
    rw [hf]
    dsimp only [slice] at hk ⊢
    obtain ⟨ha,hb,hc,hd,_,he⟩ := clip_count hk
    exact (h.inNear j _ ha hb hc hd).mono
      (add_le_add (mul_le_mul_of_nonneg_left (fade_bound hr hr' (.inl he)) hM) le_rfl)
  · intro k hk
    change Close _ _ (D.e (clip s t (L.start j) + ((D.slice L s t j).cut+k)))
    rw [hf]
    dsimp only [slice] at hk ⊢
    rw [← Nat.add_assoc]
    exact h.inMove _ _ (by omega) (by omega)

theorem Fits.slice_valid (h : D.Fits L M r s t) (hst : s ≤ t) (hL : L.Ordered)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hcount : ((L.after j-L.before j : ℕ) : ℝ) ≤ 16*S) :
    (D.slice L s t j).Valid M r S := by
  have h₀ := (clip_between hst (L.start j)).1
  have h₁ := D.slice_length hL s t j
  have h₂ := (clip_between hst (L.start (j+1))).2
  refine ⟨?_, ?_, ?_, h.left hst hL hM hr hr' j, h.right hst hL hM hr hr' j, ?_, ?_⟩
  · intro k hk
    exact h.actual (clip s t (L.start j)+k) (by omega) (by omega)
  · intro k hk
    exact h.mean (k := clip s t (L.start j)+k) (by omega) (by omega)
  · intro k hk
    exact h.nonneg (clip s t (L.start j)+k) (by omega) (by omega)
  · intro k hk
    let g := D.slice L s t j
    have hg : g.left+k < (D.slice L s t j).length := by
      change g.left+k < g.left+g.middle+g.right
      change k < g.middle at hk
      omega
    change |D.b (clip s t (L.start j) + (g.left+k+1)) - D.b _| ≤ D.e _
    rw [← Nat.add_assoc]
    exact h.bChange (k := clip s t (L.start j)+(g.left+k)) (by omega) (by omega)
  · exact le_trans (Nat.cast_le.mpr (clip_gap s t (hL j).2.1)) hcount

end Data

end Kirchhoff.Weights.Old
