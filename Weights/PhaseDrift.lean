module

public import Weights.PhaseBudget
public import Weights.PhaseAgree
public import Weights.PhaseChange

@[expose] public section

/-!
# A summable allowance for the perturbation of moving returns

The geometric approximation to each newly added half is sampled once.
On later extensions the same period array and the same geometric
majorant serve again. Only the additive errors and the uniform
pointwise tolerance change.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Gevrey.MovingProduct Unified.Stage Finset
open scoped Classical

variable {r : HalfStay.Route} {d : HalfStay.Data} {Z Y : Half}
    {K M j : ℕ} {e : ℕ → ℕ} {T U : Label → ℕ → Op} {i : Label} {P : ℕ → Op}
    {a R α A B C F q δ δ' η : ℝ} {V S H E D : ℕ → ℝ}

theorem Regular.mono (h : Regular d Z P E B q δ) (hle : δ ≤ δ') :
    Regular d Z P E B q δ' :=
  ⟨h.det,fun k hk => (h.close k hk).trans hle,fun ho => (h.flight ho).trans hle,
    h.tv.trans hle,h.nonneg,h.sum.trans hle,h.tail⟩

theorem RegularPath.mono (h : RegularPath r S H e K M T B q δ) (hle : δ ≤ δ') :
    RegularPath r S H e K M T B q δ' := by
  refine ⟨h.1,?_⟩
  intro i j hj
  obtain ⟨P,E,hp⟩ := h.2 i j hj
  exact ⟨P,E,hp.mono hle⟩

theorem Regular.move (h : Regular d Z P E B q δ) (hn : Y.count = Z.count)
    (hd : ∀ k < Y.count, (Y.A k).det = 1)
    (ht : ∑ k ∈ range Z.count, ‖Z.A k - Y.A k‖ ≤ δ')
    (hf : d.out → ‖Z.flight - Y.flight‖ ≤ δ') :
    Regular d Y P (fun k => E k + ‖Z.A k - Y.A k‖) B q (δ+δ') := by
  have hδ : 0 ≤ δ' := (sum_nonneg fun _ _ => norm_nonneg _).trans ht
  refine ⟨hd,?_,?_,?_,fun k => add_nonneg (h.nonneg k) (norm_nonneg _),?_,?_⟩
  · intro k hk
    rw [hn] at hk
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z.A k) _).trans
      (add_le_add ?_ ((single_le_sum (f := fun j => ‖Z.A j - Y.A j‖)
        (fun _ _ => norm_nonneg _) (mem_range.mpr hk)).trans ht))
    rw [norm_sub_rev]
    exact h.close k hk
  · intro ho
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ Z.flight _).trans (add_le_add ?_ (hf ho))
    rw [norm_sub_rev]
    exact h.flight ho
  · rw [hn]
    exact h.tv.trans (le_add_of_nonneg_right hδ)
  · rw [hn,sum_add_distrib]
    exact add_le_add h.sum ht
  · intro k hk
    rw [hn] at hk
    rw [norm_sub_rev,← add_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z.A k) _).trans (add_le_add ?_ le_rfl)
    rw [norm_sub_rev]
    exact h.tail k hk

def allowance (δ : ℝ) (D : ℕ → ℝ) (M : ℕ) := δ/2 + ∑ j ∈ range M, D j

theorem allowance_succ (δ : ℝ) (D : ℕ → ℝ) (M : ℕ) :
    allowance δ D (M+1) = allowance δ D M + D M := by
  rw [allowance,allowance,sum_range_succ,add_assoc]

theorem Budgeted.allowance_bounds (h : Budgeted (δ/2) D) (M : ℕ) :
    δ/2 ≤ allowance δ D M ∧ allowance δ D M ≤ δ := by
  have hx := (h.2.1.sum_le_tsum (range M) (fun j _ => h.1 j)).trans h.2.2
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun j _ => h.1 j),
    (add_le_add le_rfl hx).trans (by linarith)⟩

theorem sample_det {X : ℕ → Op} (d : HalfStay.Data) (hd : ∀ j, (X j).det = 1) (s n j : ℕ) :
    ((sample d X s n).A j).det = 1 := by
  by_cases h : d.out
  · simp only [sample,ite_eq_left h,reverseOp,det_adjugate,mirror,hd]
  simp only [sample,ite_eq_right h,shift,hd]

theorem observed_change {w : ℕ → ℝ}
    (h : ∀ k, halfCut S H e j ≤ k → k < halfEnd S H e j →
      ‖T i k - U i k‖ ≤ C * w k) :
    ∑ k ∈ range (observed r S H e T i j).count,
      ‖(observed r S H e T i j).A k - (observed r S H e U i j).A k‖ ≤
      C * ∑ k ∈ Ico (halfCut S H e j) (halfEnd S H e j), w k := by
  by_cases ho : (r.data i j).out
  · simp only [observed,sample,ite_eq_left ho,block_end]
    exact reverse_change h
  simp only [observed,sample,ite_eq_right ho]
  exact shift_change h

theorem edge_le_half (S H : ℕ → ℝ) (e : ℕ → ℕ) (j : ℕ) :
    middle S H e (j/2) ≤ halfCut S H e j := by
  rw [← halfCut_even]
  exact halfCut_mono S H e (by omega)

theorem StepClose.block (h : StepClose a R α V S H e K M T U C)
    (hj : j/2 ∈ retained K (M+1) i) :
    ∀ k, halfCut S H e j ≤ k → k < middle S H e (j/2+1) →
      ‖T i k - U i k‖ ≤ C * weight a R α V S H (outgoing S H e) K M k :=
  fun k hl => h i _ hj k ((edge_le_half ..).trans hl)

/-- One simultaneous correction. The multiplicative constant for score
differences already dominates the constant for the raw returns. -/
theorem StepClose.regular (h : StepClose a R α V S H e K M T U C)
    (hw : Schedule a R V S H) (he : ∀ m, e m ≤ width K)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (F : ℝ)
    (ht : RegularPath r S H e K (M+1) T B q δ) (hd : ∀ i j, (U i j).det = 1) :
    RegularPath r S H e K (M+1) U B q (δ + budget a R α V S H K A F C M) := by
  let w := weight a R α V S H (outgoing S H e) K M
  have hn (k) : 0 ≤ w k := (hw.weight_pos ..).le
  have hcost : C ≤ cost K A F C :=
    le_mul_of_one_le_left hC (one_le_pow₀ (le_max_of_le_right (testCost_one K hA)))
  have hrow : C * row a R α V S H (outgoing S H e) K M ≤
      budget a R α V S H K A F C M :=
    mul_le_mul hcost (row_le_prefixSup a R α V K M (common_allowed S H he))
      (hw.row_nonneg ..) (cost_nonneg _ _ _ hC)
  refine ⟨hd,?_⟩
  intro i j hj
  obtain ⟨P,E,hp⟩ := ht.2 i j hj
  have hm := (mem_retained.mp hj).2
  have he' : halfEnd S H e j ≤ middle S H e (M+1) := half_end_le _ _ _ hm
  have hl : halfEnd S H e j ≤ middle S H e (j/2+1) := half_end_le _ _ _ (Nat.lt_succ_self _)
  have hdiff (k) (ha : halfCut S H e j ≤ k) (hb : k < halfEnd S H e j) :
      ‖T i k - U i k‖ ≤ C * w k := h.block hj k ha (hb.trans_le hl)
  refine ⟨P,_,hp.move (Y := observed r S H e U i j) rfl
    (fun k _ => sample_det _ (hd i) _ _ _) ?_ ?_⟩
  · refine (observed_change hdiff).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hC) hrow)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hn _)
    intro k hk
    exact mem_range.mpr (((mem_Ico.mp hk).2.trans_le he').trans (Nat.lt_succ_self _))
  · intro ho
    simp only [observed,sample,block_end]
    have hf := flight_lt_middle S H e (Nat.lt_succ_self (j/2))
      (show j%2 = 0 from ho)
    exact (h.block hj _ (block_order ..).1 hf).trans
      ((mul_le_mul_of_nonneg_left (hw.weight_le_row (p := outgoing S H e) (M := M) α K he') hC).trans hrow)

theorem StepClose.allow (h : StepClose a R α V S H e K M T U C)
    (hw : Schedule a R V S H) (he : ∀ m, e m ≤ width K)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hD : D = budget a R α V S H K A F C)
    (ht : RegularPath r S H e K (M+1) T B q (allowance δ D M))
    (hd : ∀ i j, (U i j).det = 1) :
    RegularPath r S H e K (M+1) U B q (allowance δ D (M+1)) := by
  rw [allowance_succ]
  simpa only [hD] using h.regular hw he hA hC F ht hd

end Kirchhoff.Weights.Phase
