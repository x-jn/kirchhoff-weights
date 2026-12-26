module

public import Unified.Join
public import Kirchhoff.Analysis.Duration

@[expose] public section

/-!
# Grouping steps into complete generations

The local units are converted before summing. A node shared by two
generations is covered by a closed step in each of them.
-/

noncomputable section
namespace Kirchhoff.Unified.Join

open Set Kirchhoff.Duration
variable {b : ℕ → ℕ} {d : ℕ → ℝ} {j N : ℕ}

def spans (b : ℕ → ℕ) (d : ℕ → ℝ) (N j : ℕ) : ℝ :=
  if j < N then start d (b (j+1)) - start d (b j) else 0

theorem spans_eq (hb : Monotone b) (hj : j < N) :
    spans b d N j = ∑ s ∈ Finset.Ico (b j) (b (j+1)), d s := by
  unfold spans
  rw [ite_eq_left hj]
  exact (Finset.sum_Ico_eq_sub d (hb (Nat.le_succ j))).symm

theorem start_spans (hb : b 0 = 0) (hj : j ≤ N) :
    start (spans b d N) j = start d (b j) := by
  induction j with
  | zero => simp [hb]
  | succ j ih =>
    rw [start_succ, ih (by omega), spans, ite_eq_left (show j < N by omega)]
    ring

theorem covers_in {c : ℕ → ℝ} {l r : ℕ} (hlr : l < r) {t : ℝ}
    (ht : t ∈ Icc (c l) (c r)) :
    ∃ s ∈ Finset.Ico l r, t ∈ Icc (c s) (c (s+1)) := by
  have ht' : t ∈ Icc ((fun i => c (l+i)) 0) ((fun i => c (l+i)) (r-l)) := by
    simpa only [Nat.add_zero, Nat.add_sub_of_le hlr.le] using ht
  obtain ⟨i,hi,hi'⟩ := covers (b := fun i => c (l+i)) (Nat.sub_pos_of_lt hlr) ht'
  refine ⟨l+i, Finset.mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
  simpa only [Nat.add_assoc] using hi'

theorem start_mono (h : ∀ s, 0 ≤ d s) : Monotone (start d) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [start_succ]
  exact le_add_of_nonneg_right (h s)

end Kirchhoff.Unified.Join
