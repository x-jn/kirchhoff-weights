module

public import Kirchhoff.Statement
public import Unified.JoinBudget
public import Kirchhoff.Cascade.Bands

@[expose] public section

/-! # Four possible labels cover the moving active set -/

noncomputable section
namespace Kirchhoff.Unified.Join
open Cascade Filter Damping.Waits

def labels (j : ℕ) : Finset Label :=
  ({j, j+1} : Finset ℕ) ×ˢ (Finset.univ : Finset Letter)

theorem mem_labels {j : ℕ} {i : Label} :
    i ∈ labels j ↔ i.1 = j ∨ i.1 = j+1 := by
  simp [labels]

/-- Injectivity alone makes the minimum frequency escape. -/
theorem high_labels (e : Label ↪ ℕ) (r : ℝ) :
    ∀ᶠ j in atTop, ∀ i ∈ labels j, r ≤ Kirchhoff.freq (e i) := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have h : ∀ᶠ j in atTop, ∀ k ∈ Finset.range n, ∀ i ∈ labels j, e i ≠ k := by
    apply (eventually_all_finite (Finset.range n).finite_toSet).mpr
    intro k _
    by_cases hk : k ∈ Set.range e
    · obtain ⟨l,rfl⟩ := hk
      filter_upwards [eventually_gt_atTop l.1] with j hj i hi he
      have hil := e.injective he
      rw [hil,mem_labels] at hi
      omega
    exact Eventually.of_forall fun _ i _ he => hk ⟨i,he⟩
  filter_upwards [h] with j hj i hi
  have hni : n ≤ e i :=
    Nat.le_of_not_lt fun hlt => hj _ (Finset.mem_range.mpr hlt) _ hi rfl
  unfold Kirchhoff.freq
  exact hn.le.trans ((Nat.cast_le.mpr hni).trans (le_add_of_nonneg_right zero_le_one))

variable {S H : ℕ → ℝ} {p : ℕ → ℕ} {j s : ℕ}

theorem edge_at (hs : s ∈ Finset.Ico (boundary S H p j) (boundary S H p (j+1))) :
    ∃ m, m / 4 = j ∧ s ∈ Finset.Ico (middle S H p m) (middle S H p (m+1)) ∧
      activeAt m ⊆ labels j := by
  have hp : ∀ i, 0 < edgeSteps S H p i := by
    intro i
    unfold edgeSteps
    omega
  let m := generation _ hp s
  have hm : s ∈ Finset.Ico (middle S H p m) (middle S H p (m+1)) := generation_mem hp s
  have hq : m/4 = j :=
    (nodeGen_of_edge S H p (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2).symm.trans
      (owns_step hs)
  refine ⟨m,hq,hm,?_⟩
  intro i hi
  rw [mem_labels, ← hq]
  exact mem_active_generation hi

end Kirchhoff.Unified.Join
