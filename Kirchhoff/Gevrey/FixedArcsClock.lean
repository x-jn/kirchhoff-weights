module

public import Kirchhoff.Gevrey.FixedArcsData

@[expose] public section

/-!
# Uniform time envelopes for finite fixed-energy itineraries

Only the counts up to the last mark are constrained. They can be chosen
independently for different cutoffs. Retaining both H j and H (j+1) in the
upper bound avoids a ratio restriction on consecutive waits.

The edge summation adapts Jianuo Xu, `Analysis/Clock`,
4b330a2d82b80b1d2d35148af923ff28271aed96 (CC BY 4.0).
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Set

variable {N C j : ℕ} {w : ℕ → ℕ} {a r η l u β E : ℝ}
  {e : Label ↪ ℕ} {H : ℕ → ℝ} {A : ArcTable N w}

/-- The bounded waiting window is needed only on this finite itinerary. -/
def FixedWindow (H : ℕ → ℝ) (C N : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ m ≤ 4*N, (w m : ℝ) ∈ Icc (H (m/4)) (H (m/4) + C)

def fixedLower (H : ℕ → ℝ) (a r l : ℝ) (j : ℕ) := 4*l*H j / (r*a^j)

def fixedUpper (H : ℕ → ℝ) (C : ℕ) (a r u : ℝ) (j : ℕ) :=
  4*u*(1 + 2*(C:ℝ) + 2*H j + H (j+1)) / (r*a^j)

theorem fixedLower_pos (hH : ∀ j, 0 < H j) (ha : 1 < a) (hr : 0 < r) (hl : 0 < l)
    (j : ℕ) : 0 < fixedLower H a r l j := by
  have ha₀ := zero_lt_one.trans ha
  have h := hH j
  unfold fixedLower
  positivity

theorem fixedUpper_summable (ha : 1 < a) (hH : Summable (fun j => H j * (a⁻¹)^j))
    (C : ℕ) (r u : ℝ) : Summable (fixedUpper H C a r u) := by
  have ha₀ := zero_lt_one.trans ha
  have hg : Summable (fun j : ℕ => (a⁻¹)^j) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)
  have ht : Summable (fun j : ℕ => H (j+1) * (a⁻¹)^j) := by
    refine ((hH.comp_injective Nat.succ_injective).mul_right a).congr fun j => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ]
    field_simp
  refine ((((hg.mul_left (1 + 2*(C:ℝ))).add (hH.mul_left 2)).add ht).mul_left
    (4*u/r)).congr fun j => ?_
  unfold fixedUpper
  rw [inv_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem FixedWindow.length (hw : FixedWindow H C N w) (hH : ∀ j, 0 < H j)
    {m : ℕ} (hm : m < 4*N) :
    (Trial.length w m : ℝ) ∈ Icc (H (m/4))
      (1 + 2*(C:ℝ) + 2*H (m/4) + H (m/4 + 1)) := by
  have h₀ := hw m hm.le
  have h₁ := hw (m+1) hm
  rw [Trial.length, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  constructor
  · linarith [h₀.1, Nat.cast_nonneg (α := ℝ) (w (m+1))]
  · rcases (show (m+1)/4 = m/4 ∨ (m+1)/4 = m/4+1 by omega) with h | h
    · rw [h] at h₁
      linarith [h₀.2, h₁.2, hH (m/4+1)]
    · rw [h] at h₁
      linarith [h₀.2, h₁.2, hH (m/4)]

theorem FixedFits.edge_time (h : A.FixedFits e r a η H l u β E)
    (hw : FixedWindow H C N w) (hH : ∀ j, 0 < H j)
    (ha : 1 < a) (hr : 0 < r) (hl : 0 < l) (hlu : l ≤ u)
    (hj : j < N) (q : Fin 4) :
    let P := A.fixedPlan e r a
    Clock.edge w (fun _ k => P.duration k / P.scale k) N j q ∈
      Icc (fixedLower H a r l j / 4) (fixedUpper H C a r u j / 4) := by
  let m := 4*j+q.val
  have ha₀ := zero_lt_one.trans ha
  have hu := hl.trans_le hlu
  have hm : m < 4*N := by unfold m; omega
  have hq : m / 4 = j := by unfold m; omega
  have hc := hw.length hH hm
  rw [hq] at hc
  have hs := h.physical_time ha hr m hm
  rw [hq] at hs
  dsimp only
  rw [Clock.edge, ite_eq_left hj, Clock.span]
  constructor
  · refine le_trans ?_ (Finset.sum_le_sum
      (s := Finset.range (Trial.length w m))
      (fun k hk => (hs k (Finset.mem_range.mp hk)).1))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc.1 (by positivity : 0 ≤ l / (r*a^j)))
    unfold fixedLower
    exact le_of_eq (by ring)
  · refine le_trans (Finset.sum_le_sum
      (s := Finset.range (Trial.length w m))
      (fun k hk => (hs k (Finset.mem_range.mp hk)).2)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hc.2 (by positivity : 0 ≤ u / (r*a^j))) ?_
    unfold fixedUpper
    exact le_of_eq (by ring)

theorem FixedFits.generation_time (h : A.FixedFits e r a η H l u β E)
    (hw : FixedWindow H C N w) (hH : ∀ j, 0 < H j)
    (ha : 1 < a) (hr : 0 < r) (hl : 0 < l) (hlu : l ≤ u) (hj : j < N) :
    genDuration w (A.fixedPlan e r a) j ∈ Icc (fixedLower H a r l j) (fixedUpper H C a r u j) := by
  have he := h.edge_time hw hH ha hr hl hlu hj
  have hsum (x : ℝ) : (∑ _ : Fin 4, x/4) = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold genDuration Clock.duration Duration.total
  constructor
  · rw [← hsum (fixedLower H a r l j)]
    exact Finset.sum_le_sum fun q _ => (he q).1
  · rw [← hsum (fixedUpper H C a r u j)]
    exact Finset.sum_le_sum fun q _ => (he q).2

#print axioms fixedUpper_summable
#print axioms FixedFits.generation_time

end Kirchhoff.Cascade.Trial.ArcTable
