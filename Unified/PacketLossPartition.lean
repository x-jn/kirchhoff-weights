module

public import Unified.PacketLossAggregate

@[expose] public section

/-!
# Summation over the retained and newly charged labels

Only the recently introduced modes and the active modes use the
extra rate. Their union has at most two members in each generation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Finset Cascade Damping.Waits
open Loss (Compact)

def extra (κ : Compact) (a R α : ℝ) (S : ℕ → ℝ) (j : ℕ) (i : Label) :=
  (2 * κ.U^2 * (freq R a j)⁻¹) * (freq R a i.1 * cutoff α S i.1 ^ 2)

variable {κ : Compact} {a R α q e D D' : ℝ} {S : ℕ → ℝ} {j : ℕ}
    {A O J : Finset Label} {F : Finset ℕ}

theorem extra_nonneg (ha : 0 < a) (hR : 0 < R) (i : Label) :
    0 ≤ extra κ a R α S j i := by
  have := freq_pos hR ha i.1
  have := freq_pos hR ha j
  unfold extra
  positivity

theorem extra_le (ha : 0 < a) (hR : 0 < R)
    (hJ : ∀ i ∈ J, i.1 ∈ F) :
    2 * κ.T * ∑ i ∈ J, extra κ a R α S j i ≤ passiveTail a R α κ.recent S j F := by
  have hl (l) := freq_pos hR ha l
  have hk := κ.hT
  have hw := hl j
  unfold extra
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Loss.sum_labels
    (fun l => freq R a l * cutoff α S l ^ 2)
    (fun l => mul_nonneg (hl l).le (sq_nonneg _)) hJ) (by positivity))
    (by positivity)).trans_eq ?_
  unfold passiveTail Compact.recent
  ring

theorem compare_sums {f g : Label → ℝ → ℝ}
    (ha : 0 < a) (hR : 0 < R) (hq : 0 ≤ q)
    (hsep : Disjoint A O) (hsep' : Disjoint (A ∪ O) J)
    (hA : A.card ≤ 4) (hO : ∑ l ∈ O.image Prod.fst, cutoff α S l ≤ 1)
    (hF : ∀ i ∈ A ∪ J, i.1 ∈ F)
    (hD : D ∈ Set.Icc 0 κ.T) (hD' : D' ∈ Set.Icc 0 κ.T) (hd : |D-D'| ≤ e)
    (hf : ContinuousOn (∑ i ∈ A ∪ O ∪ J, f i) (Set.Icc 0 D))
    (hg : ContinuousOn (∑ i ∈ A ∪ O, g i) (Set.Icc 0 D'))
    (act : ∀ i ∈ A, RateBounds κ q e D D' 1 (extra κ a R α S j i) (f i) (g i))
    (old : ∀ i ∈ O, RateBounds κ q e D D' (cutoff α S i.1) 0 (f i) (g i))
    (new : ∀ i ∈ J, RateBounds κ q e D D' 0 (extra κ a R α S j i) (f i) 0) :
    |(∫ t in (0:ℝ)..D, (∑ i ∈ A ∪ O ∪ J, f i) t) -
      ∫ t in (0:ℝ)..D', (∑ i ∈ A ∪ O, g i) t| ≤
      κ.multiplier * q * e + passiveTail a R α κ.recent S j F := by
  have h₁ := RateBounds.sum (I := A) (x := fun _ => 1) (y := extra κ a R α S j)
    (F := f) (G := g) act
  have h₂ := RateBounds.sum (I := O) (x := fun i : Label => cutoff α S i.1) (y := fun _ => 0)
    (F := f) (G := g) old
  have h₃ := RateBounds.sum (I := J) (x := fun _ => 0) (y := extra κ a R α S j)
    (F := f) (G := fun _ => 0) new
  have h := (h₁.add h₂).add h₃
  have haj : Disjoint A J := hsep'.mono_left Finset.subset_union_left
  simp only [sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,
    ← sum_union hsep, ← sum_union hsep', ← sum_union haj] at h
  have hx := Loss.sum_labels (I := O) (F := O.image Prod.fst) (cutoff α S)
    (fun _ => (cutoff_pos ..).le) (fun _ hi => mem_image_of_mem Prod.fst hi)
  have hm : (A.card : ℝ) + ∑ i ∈ O, cutoff α S i.1 ≤ 6 := by
    have ha' : (A.card : ℝ) ≤ 4 := by exact_mod_cast hA
    linarith only [ha',hx,hO]
  have hr : 0 ≤ ∑ i ∈ A ∪ J, extra κ a R α S j i :=
    sum_nonneg fun i _ => extra_nonneg ha hR i
  exact (h.integral hD hD' hq hr hm hd hf hg).trans
    (add_le_add_right (extra_le ha hR hF) _)

end Kirchhoff.Unified.Stage.PacketLoss
