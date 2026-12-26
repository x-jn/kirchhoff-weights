module

public import Kirchhoff.Gevrey.MovingProductData

@[expose] public section

/-!
# Variation of constants for products in a moving normal form

The artificial trajectory at length j uses the *current* generator
and all the previously accumulated phase or contraction factors.
Only the changes of generator enter the error sum.
-/

noncomputable section
namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.Directions
open MovingSpectrum Finset Filter
open scoped Topology

section Products

variable {R : Type*} [NormedRing R]
variable {A : ℕ → R} {r n : ℕ} {C : ℝ}

/-- Exact variation of constants for any approximate trajectory X. -/
theorem telescope (A X : ℕ → R) (hX : X 0 = 1) (r n : ℕ) :
    X n - segment A r n =
      ∑ j ∈ range n, segment A (r+j+1) (n-(j+1)) *
        (X (j+1) - A (r+j) * X j) := by
  let F := fun j => segment A (r+j) (n-j) * X j
  have h : F n - F 0 = X n - segment A r n := by simp [F,hX]
  rw [← h, ← sum_range_sub]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  dsimp [F]
  rw [show n-j = n-(j+1)+1 by omega, segment_succ_left A,
    ← Nat.add_assoc r j 1, mul_sub, ← mul_assoc]

/-- Only shorter products than the product being estimated are needed. -/
theorem telescope_bound {X : ℕ → R} (hX : X 0 = 1)
    (hC : 0 ≤ C) (hA : ∀ j < n, ‖segment A (r+j+1) (n-(j+1))‖ ≤ C)
    {e : ℕ → ℝ} (he : ∀ j < n, ‖X (j+1) - A (r+j) * X j‖ ≤ e (r+j)) :
    ‖segment A r n - X n‖ ≤ C * ∑ j ∈ range n, e (r+j) := by
  rw [norm_sub_rev, telescope A X hX, mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro j hj
  have h := mem_range.mp hj
  exact (norm_mul_le ..).trans (mul_le_mul (hA j h) (he j h) (norm_nonneg _) hC)

/-- A nonnegative error budget also bounds every subinterval. -/
theorem subsum {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j) {s k : ℕ}
    (hr : r ≤ s) (hn : s+k ≤ r+n) :
    (∑ j ∈ range k, e (s+j)) ≤ ∑ j ∈ range n, e (r+j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : a+k ≤ n := by omega
  have hm := sum_le_sum_of_subset_of_nonneg (f := fun j => e (r+j))
    (range_mono h) (fun j _ _ => he (r+j))
  rw [sum_range_add] at hm
  simp only [← Nat.add_assoc] at hm
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => he _)) hm

/-- The half bound closes by induction, with no a priori bound on
the actual subproducts. -/
theorem subproducts (hC : 0 ≤ C) {e : ℕ → ℝ} (he : ∀ j, 0 ≤ e j)
    (hsmall : (∑ j ∈ range n, e (r+j)) ≤ 1/2)
    (hmodel : ∀ s k, r ≤ s → s+k ≤ r+n → ∃ X : ℕ → R, X 0 = 1 ∧ ‖X k‖ ≤ C ∧
      ∀ j < k, ‖X (j+1) - A (s+j) * X j‖ ≤ e (s+j)) :
    ∀ s k, r ≤ s → s+k ≤ r+n → ‖segment A s k‖ ≤ 2*C := by
  intro s k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    intro hs hk
    obtain ⟨X,hX,hb,hd⟩ := hmodel s k hs hk
    have hb' := (subsum he hs hk).trans hsmall
    have h : ∀ j < k, ‖segment A (s+j+1) (k-(j+1))‖ ≤ 2*C :=
      fun j hj => ih _ (by omega) _ (by omega) (by omega)
    refine (norm_le_norm_sub_add _ (X k)).trans ?_
    have ht := telescope_bound hX (by positivity) h hd
    exact (add_le_add (ht.trans (mul_le_mul_of_nonneg_left hb' (by positivity))) hb).trans
      (by linarith)

end Products


/-- The two realizations use addition of angles (in multiplicative notation)
and multiplication of contraction factors. -/
structure Chart {S : Type*} [Monoid S] (U : Op) (δ C : ℝ)
    (ok : S → Prop) (x : Op → S) (F : Op → S → Op) : Prop where
  radius : 0 < δ
  one : 1 ≤ C
  good_one : ok 1
  good_mul : ∀ t s, ok t → ok s → ok (t*s)
  good_step : ∀ {W}, ‖W - U‖ ≤ δ → ok (x W)
  id : ∀ W, F W 1 = 1
  step : ∀ {W}, ‖W - U‖ ≤ δ → W.det = 1 → F W (x W) = (root W)⁻¹ • W
  mul : ∀ {W}, ‖W - U‖ ≤ δ → W.det = 1 → ∀ t s, F W t * F W s = F W (t*s)
  bound : ∀ {W}, ‖W - U‖ ≤ δ → ∀ t, ok t → ‖F W t‖ ≤ C
  lip : ∀ {W V}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ → ∀ t, ok t →
    ‖F W t - F V t‖ ≤ C * ‖W - V‖

/-- The cost charged to a step includes the change of generator to the
next node. The terminal value can be chosen to be the nominal period. -/
def cost (A W : ℕ → Op) (C : ℝ) (j : ℕ) : ℝ :=
  C * (‖A j - (root (W j))⁻¹ • W j‖ + ‖W j - W (j+1)‖)

namespace Chart

variable {S : Type*} [Monoid S] {U : Op} {δ C : ℝ}
  {ok : S → Prop} {x : Op → S} {F : Op → S → Op}
  {W A : ℕ → Op} {r n : ℕ}
  (h : Chart U δ C ok x F)

include h

theorem good_segment (hw : ∀ j, ‖W j - U‖ ≤ δ) (s k : ℕ) :
    ok (segment (x ∘ W) s k) := by
  induction k with
  | zero => exact h.good_one
  | succ k ih => exact h.good_mul _ _ (h.good_step (hw _)) ih

theorem defect (hw : ∀ j, ‖W j - U‖ ≤ δ) (hd : ∀ j, (W j).det = 1) (s k : ℕ) :
    ‖F (W (s+(k+1))) (segment (x ∘ W) s (k+1)) -
      A (s+k) * F (W (s+k)) (segment (x ∘ W) s k)‖ ≤ cost A W C (s+k) := by
  rw [← Nat.add_assoc s k 1, cost, mul_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (F (W (s+k)) (segment (x ∘ W) s (k+1))) _).trans
  rw [add_comm (C * _) (C * _)]
  apply add_le_add
  · rw [norm_sub_rev]
    exact h.lip (hw _) (hw _) _ (h.good_segment hw s (k+1))
  · rw [segment_succ, Function.comp_apply, ← h.mul (hw _) (hd _),
      h.step (hw _) (hd _), ← sub_mul, mul_comm C]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      (h.bound (hw _) _ (h.good_segment hw s k)) (norm_nonneg _)) |>.trans
      (le_of_eq (by rw [norm_sub_rev]))

theorem estimate (hw : ∀ j, ‖W j - U‖ ≤ δ) (hd : ∀ j, (W j).det = 1)
    (he : (∑ j ∈ range n, cost A W C (r+j)) ≤ 1/2) :
    (∀ s k, r ≤ s → s+k ≤ r+n → ‖segment A s k‖ ≤ 2*C) ∧
    ‖segment A r n - F (W (r+n)) (segment (x ∘ W) r n)‖ ≤
      2*C * ∑ j ∈ range n, cost A W C (r+j) := by
  have hc : 0 ≤ C := zero_le_one.trans h.one
  have hp : ∀ j, 0 ≤ cost A W C j := fun j => by unfold cost; positivity
  have hb := subproducts hc hp he (A := A) (fun s k _ _ =>
    ⟨fun j => F (W (s+j)) (segment (x ∘ W) s j), h.id _, h.bound (hw _) _
      (h.good_segment hw s k), fun j _ => h.defect hw hd s j⟩)
  refine ⟨hb, ?_⟩
  exact telescope_bound (A := A) (r := r) (n := n) (e := cost A W C)
    (X := fun j => F (W (r+j)) (segment (x ∘ W) r j)) (h.id _)
    (by positivity) (fun j hj => hb _ _ (by omega) (by omega))
    (fun j _ => h.defect hw hd _ j)

end Chart

end Kirchhoff.Gevrey.MovingProduct
