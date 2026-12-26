module

public import Unified.RestoreLabels
public import Unified.StageMoments
public import Unified.StageCalendar

@[expose] public section

/-!
# Exactly the old labels carried into the model

The cutoff is expressed as an inequality before using natural-number
subtraction. In particular generation zero is not retained by mistake
when there are too few generations for any label to qualify.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Stage Finset Damping.Waits

def oldLabels (K M : ℕ) : Finset Label :=
  range (M/4 - (K+2)) ×ˢ (univ : Finset Letter)

def incomingPassive (M : ℕ) : Finset Label :=
  Restore.support M \ activeAt (M-1)

variable {K M : ℕ} {i : Label}

@[simp] theorem mem_old : i ∈ oldLabels K M ↔ i.1 + K + 3 ≤ M/4 := by
  simp only [oldLabels, mem_product, mem_range, mem_univ, and_true]
  omega

@[simp] theorem old_zero (K : ℕ) : oldLabels K 0 = ∅ := by simp [oldLabels]

theorem old_before (hi : i ∈ oldLabels K M) :
    removeEdge i + 1 ≤ 4*(i.1+K+1) ∧ 4*(i.1+K+1)+8 ≤ M := by
  have := mem_old.mp hi
  unfold removeEdge
  split <;> omega

theorem old_band (hi : i ∈ oldLabels K M) {s N : ℕ} (hs : s ∈ futureBand K N i) :
    s < 4*(i.1+K+1) ∧ s+8 < M := by
  have h := (mem_future_iff ..).mp hs
  have := old_before hi
  unfold WithinBand at h
  omega

theorem old_passive (K M : ℕ) : oldLabels K M ⊆ incomingPassive M := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := old_before hi
  have h₃ := intro_le_remove i
  rw [incomingPassive, mem_sdiff, Restore.mem_support, mem_active_iff]
  omega

theorem old_disjoint (K M : ℕ) : Disjoint (activeAt M) (oldLabels K M) := by
  refine disjoint_left.mpr fun i hi ho => ?_
  have := (mem_active_iff ..).mp hi
  obtain ⟨h₁,h₂⟩ := old_before ho
  omega

theorem mark_disjoint (K M : ℕ) {m : ℕ} (hm : m = M ∨ m = M+1) :
    Disjoint (supportAt m) (oldLabels K M) := by
  apply (old_disjoint K M).mono_left
  rcases hm with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

theorem omitted_recent {I : Finset Label} (hi : i ∈ I \ oldLabels K M) :
    M/4 ≤ i.1+K+2 := by
  have := mt mem_old.mpr (mem_sdiff.mp hi).2
  omega

/-- Both letters are paid once per generation, regardless of stage. -/
theorem sum_labels (I : Finset Label) {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) :
    (∑ i ∈ I, f i.1) ≤ 2 * ∑ l ∈ I.image Prod.fst, f l := by
  have hs : I ⊆ (I.image Prod.fst ×ˢ (univ : Finset Letter)) :=
    fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i.1)).trans ?_
  rw [sum_product, mul_sum]
  exact sum_le_sum fun _ _ => by simp [nsmul_eq_mul]

theorem family_sum {a α c C η : ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (n : ℕ) (hc : 0 < c)
    (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ R : ℝ in Filter.atTop, ∀ I : Finset Label,
      C * ∑ i ∈ I, moment a R α (𝒮 R) n c i.1 ≤ η := by
  filter_upwards [h.schedules, h.small_moment hα n hc (show 0 ≤ C*2 by positivity) hη]
    with R t hb
  intro I
  exact (mul_le_mul_of_nonneg_left (sum_labels I (t.moment_nonneg α n c)) hC).trans
    ((mul_assoc _ _ _).symm.trans_le (hb _))

end Kirchhoff.Unified.Forecast
