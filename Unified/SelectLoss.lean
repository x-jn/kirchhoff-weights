module

public import Unified.Select
public import Weights.PhaseBudget

@[expose] public section

/-!
# Loss for a fixed old prefix

The maximum in the one-edge proposition is only over the proposed
outgoing integer. The larger maximum over all prefixes is used for
summability. The local comparison below keeps these two quantities
separate and includes the final node in the weight sum.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Directions Weights.Phase Finset

variable {a R α A B C η level : ℝ} {V S H : ℕ → ℝ} {K M n : ℕ}
    {e f : ℕ → ℕ} {r : HalfStay.Route} {T U : Label → ℕ → Op}
    {P : ℕ → Label → ℕ → Op}

def proposalRow (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ) (K M n : ℕ) : ℝ :=
  Stage.row a R α V S H (Weights.Phase.outgoing S H (schedule S H e M n)) K M

def localMaximum (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ) : ℝ :=
  sSup (proposalRow a R α V S H e K M '' (window S H K M : Set ℕ))

theorem localMaximum_attained (a R α : ℝ) (V S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ) :
    let p := proposalRow a R α V S H e K M
    ∃ n ∈ window S H K M, p n = localMaximum a R α V S H e K M ∧
      ∀ m ∈ window S H K M, p m ≤ p n := by
  intro p
  have hn : (window S H K M).Nonempty :=
    ⟨minimum S H M,mem_Icc.mpr ⟨le_rfl,Nat.le_add_right ..⟩⟩
  obtain ⟨n,hm,hmax⟩ := exists_max_image _ p hn
  let I := p '' (window S H K M : Set ℕ)
  have hmem : p n ∈ I := ⟨n,hm,rfl⟩
  have hupper : ∀ x ∈ I, x ≤ p n := by
    rintro _ ⟨m,h,rfl⟩
    exact hmax m h
  exact ⟨n,hm,le_antisymm (le_csSup (show BddAbove I from ⟨p n,hupper⟩) hmem)
    (csSup_le ⟨p n,hmem⟩ hupper),hmax⟩

theorem proposalRow_le (a R α : ℝ) (V : ℕ → ℝ) (e : ℕ → ℕ) (hn : n ∈ window S H K M) :
    proposalRow a R α V S H e K M n ≤ localMaximum a R α V S H e K M := by
  obtain ⟨_,_,he,hmax⟩ := localMaximum_attained a R α V S H e K M
  exact (hmax n hn).trans_eq he

theorem localMaximum_le (a R α : ℝ) (V S H : ℕ → ℝ) (M : ℕ) (he : ∀ j, e j ≤ width K) :
    localMaximum a R α V S H e K M ≤ Stage.prefixSup a R α V S H K (width K) M := by
  obtain ⟨_,hn,heq,_⟩ := localMaximum_attained a R α V S H e K M
  rw [← heq]
  exact Stage.row_le_prefixSup a R α V K M (common_allowed S H (propose_bounded he hn))

theorem localMaximum_agree (a R α : ℝ) (V S H : ℕ → ℝ) (K : ℕ)
    (h : ∀ j < M, e j = f j) :
    localMaximum a R α V S H e K M = localMaximum a R α V S H f K M := by
  have hr (n) : proposalRow a R α V S H e K M n = proposalRow a R α V S H f K M n := by
    have he : ∀ j ≤ M, Weights.Phase.outgoing S H (schedule S H e M n) j =
        Weights.Phase.outgoing S H (schedule S H f M n) j := by
      intro j hj
      rcases hj.eq_or_lt with rfl|hl
      · simp only [Weights.Phase.outgoing,schedule,propose,Function.update_self]
      rw [Weights.Phase.outgoing,Weights.Phase.outgoing,schedule,schedule,propose_before _ _ _ _ _ hl,
        propose_before _ _ _ _ _ hl,h _ hl]
    unfold proposalRow Stage.row
    rw [← Stage.middle_congr he S H le_rfl]
    exact sum_congr rfl fun _ hs => Stage.weight_congr he (Nat.le_of_lt_succ (mem_range.mp hs))
  unfold localMaximum
  rw [funext hr]

def lossConstant (K : ℕ) (A B C : ℝ) : ℝ := max 1 (cost K A B C)

theorem lossConstant_one (K : ℕ) (A B C : ℝ) : 1 ≤ lossConstant K A B C := le_max_left ..

/-- The trial only has to match on the retained edges of each label. -/
theorem Selected.local_close
    (hs : Selected r S H e K M T P η level n)
    (hw : Stage.Schedule a R V S H)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hend : EndpointBounds r K B)
    (ht : LocalBounds r S H (schedule S H e M n) K (M+1) (P n) A)
    (hu : LocalBounds r S H (schedule S H e M n) K (M+1) U A)
    (h : StepClose a R α V S H (schedule S H e M n) K M (P n) U C) :
    Close K r.H (M+1) (scores r S H (schedule S H e M n) (P n))
      (scores r S H (schedule S H e M n) U)
      (lossConstant K A B C * localMaximum a R α V S H e K M) := by
  let p := schedule S H e M n
  let w := Stage.weight a R α V S H (Weights.Phase.outgoing S H p) K M
  have hw' (s : ℕ) : 0 ≤ w s := (hw.weight_pos ..).le
  have hc := prepared_close (w := w) hA hC hend ht hu (fun s _ => hw' s)
    (fun i _ _ t hb s hl hx => by
      obtain ⟨k,hk,ha,hb'⟩ := t.locate hb hl hx
      exact h i k hk s ha hb')
  have hr : ∑ s ∈ range (middle S H p (M+1)), w s ≤ proposalRow a R α V S H e K M n :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) (fun _ _ _ => hw' _)
  have hb := hr.trans (proposalRow_le a R α V e hs.mem)
  exact fun i x y t hy => (hc i x y t hy).trans
    (mul_le_mul (show cost K A B C ≤ lossConstant K A B C from le_max_right ..) hb
      (sum_nonneg fun s _ => hw' s) (zero_le_one.trans (lossConstant_one ..)))

end Kirchhoff.Unified.Select
