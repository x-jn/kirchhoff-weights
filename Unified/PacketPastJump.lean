module

public import Unified.PacketPastRate

@[expose] public section

/-!
# Jump sums with an arbitrary continuous comparison path

At each endpoint the mismatch of the stiffness is charged to the
error on that step. No estimate on the closeness of derivatives at
a join is required.
-/

noncomputable section
namespace Damping.Transfer.Arc

open Finset Kirchhoff.Weights.Old

variable {s t : ℕ} {M k : ℝ} {A : ℕ → Arc} {P : ℕ → Period}
    {ρ E : ℕ → ℝ}

theorem neighbors {w f : ℕ → ℝ}
    (hw : ∀ u ∈ Ico s t, 0 ≤ w u)
    (hj : ∀ u ∈ Ico s t, f u ≤ w u + if u+1 < t then w (u+1) else 0) :
    (∑ u ∈ Ico s t, f u) ≤ 2 * ∑ u ∈ Ico s t, w u := by
  refine (sum_le_sum hj).trans ?_
  rw [sum_add_distrib,two_mul,← sum_filter]
  apply add_le_add le_rfl
  let I := (Ico s t).filter (fun u => u+1 < t)
  have hs : I.image Nat.succ ⊆ Ico s t := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hu,hv⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp hu).1.trans (Nat.le_succ _),hv⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := w) hs (fun u hu _ => hw u hu)
  rw [sum_image (fun _ _ _ _ h => Nat.succ.inj h)] at he
  exact he

theorem period_start (A : Arc) : A.period.curve 0 = A.c 0 := by
  simp [period,Period.ofPhysical]

theorem period_stop (A : Arc) : A.period.curve 1 = A.c A.duration := by
  simp [period,Period.ofPhysical]

theorem nearby (hp : ∀ u ∈ Ico s t, Period.Close (P u) (A u).period (E u))
    (hc : ∀ u, s ≤ u → u+1 < t → (P u).curve 1 = (P (u+1)).curve 0)
    (ha : ∀ u ∈ Ico s t, (A u).Valid M k) (hρ : ∀ u ∈ Ico s t, 0 < ρ u) :
    ∑ u ∈ Ico s t, nodeLoss A ρ t u ≤
      2 * ((∑ u ∈ Ico s t, E u) + M * ∑ u ∈ Ico s t, (ρ u)⁻¹) := by
  rw [mul_sum,← sum_add_distrib]
  have hw (u : ℕ) (hu : u ∈ Ico s t) : 0 ≤ E u + M*(ρ u)⁻¹ :=
    add_nonneg (hp u hu).nonneg
      (mul_nonneg ((ha u hu).time.trans (ha u hu).time_le) (inv_nonneg.mpr (hρ u hu).le))
  refine neighbors hw ?_
  intro u hu
  unfold nodeLoss
  by_cases h : u+1 < t
  · rw [ite_eq_left h,ite_eq_left h,jump,← period_start,← period_stop]
    have hv : u+1 ∈ Ico s t :=
      mem_Ico.mpr ⟨(mem_Ico.mp hu).1.trans (Nat.le_succ _),h⟩
    have h₀ := (hp (u+1) hv).2 0 ⟨le_rfl,zero_le_one⟩
    have h₁ := (hp u hu).2 1 ⟨zero_le_one,le_rfl⟩
    rw [hc u (mem_Ico.mp hu).1 h] at h₁
    rw [abs_sub_comm] at h₀
    have hx := (abs_sub_le _ _ _).trans (add_le_add h₀ h₁)
    refine (add_le_add hx (abs_sub ..)).trans ?_
    rw [abs_div,abs_div,abs_of_pos (hρ _ hv),abs_of_pos (hρ _ hu)]
    have he := div_le_div_of_nonneg_right ((ha _ hu).d1 _ (ha _ hu).finish) (hρ _ hu).le
    have hs := div_le_div_of_nonneg_right ((ha _ hv).d1 _ (ha _ hv).start) (hρ _ hv).le
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    linarith only [he,hs]
  rw [ite_eq_right h,ite_eq_right h,add_zero]
  exact hw u hu

theorem total_near (hm : 1 ≤ M)
    (hp : ∀ u ∈ Ico s t, Period.Close (P u) (A u).period (E u))
    (hc : ∀ u, s ≤ u → u+1 < t → (P u).curve 1 = (P (u+1)).curve 0)
    (ha : ∀ u ∈ Ico s t, (A u).Valid M k) (hρ : ∀ u ∈ Ico s t, 0 < ρ u)
    (he : 2 * ∑ u ∈ Ico s t, E u ≤ 1) :
    totalCost A ρ M s t ≤ rate (2*M) * (∑ u ∈ Ico s t, (ρ u)⁻¹) + price (2*M) := by
  have h := zero_lt_one.trans_le hm
  have hp₀ := price_nonneg h
  have hw := sum_nonneg (fun u hu => (inv_pos.mpr (hρ u hu)).le)
  unfold totalCost
  linarith only [mul_le_mul_of_nonneg_left (nearby hp hc ha hρ) hp₀,
    mul_le_mul_of_nonneg_left he hp₀,mul_le_mul_of_nonneg_right (rate_reserve hm) hw,
    price_twice h]

end Damping.Transfer.Arc
