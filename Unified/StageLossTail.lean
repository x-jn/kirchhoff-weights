module

public import Unified.StageEnergy
public import Damping.Arcs
public import Kirchhoff.Cascade.Bands

@[expose] public section

/-!
# Contributions of the two labels per generation

The finite set of recent labels need not be the full set, and its
image by the generation map may be strictly smaller than the range
chosen for the passive tail in the energy estimate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Loss

open Finset Cascade Damping.Arcs Damping.Waits Real

variable {a R α H T U D : ℝ} {S : ℕ → ℝ} {j : ℕ}
  {I : Finset Label} {F : Finset ℕ} {d : Label → ℝ} {v : Label → ℝ → ℝ}

theorem at_most_two (I : Finset Label) (l : ℕ) :
    (I.filter fun i => i.1 = l).card ≤ 2 := by
  have hs : I.filter (fun i => i.1 = l) ⊆ ({(l,Letter.F),(l,Letter.G)} : Finset Label) := by
    rintro ⟨k,b⟩ hi
    have he : k = l := (mem_filter.mp hi).2
    subst k
    cases b <;> simp
  exact (card_le_card hs).trans (by simp)

theorem sum_labels (p : ℕ → ℝ) (hp : ∀ l, 0 ≤ p l) (hf : ∀ i ∈ I, i.1 ∈ F) :
    ∑ i ∈ I, p i.1 ≤ 2 * ∑ l ∈ F, p l := by
  rw [← sum_fiberwise_of_maps_to' (show ∀ i ∈ I, (fun x : Label => x.1) i ∈ F from hf) p,Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_two I l) (hp l)

theorem active_card (m : ℕ) : (activeAt m).card ≤ 4 := by
  unfold activeAt
  exact (card_union_le _ _).trans (by rw [support_card,support_card])

theorem sum_speed {A : Finset Label} {t : ℝ} (ha : A.card ≤ 4) (hU : 0 ≤ U)
    (hε : ∑ l ∈ I.image Prod.fst, cutoff α S l ≤ 1)
    (hv : ∀ i ∈ A, |v i t| ≤ U)
    (hw : ∀ i ∈ I, |v i t| ≤ U * cutoff α S i.1) :
    ∑ i ∈ A ∪ I, |v i t| ≤ 6*U := by
  have h₁ : ∑ i ∈ A, |v i t| ≤ 4*U := by
    refine (sum_le_sum hv).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hU
  have h₂ : ∑ i ∈ I, |v i t| ≤ 2*U := by
    refine (sum_le_sum hw).trans ?_
    rw [← Finset.mul_sum,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((sum_labels (cutoff α S) (fun _ => (cutoff_pos ..).le)
      (fun i hi => mem_image_of_mem Prod.fst hi)).trans
      (mul_le_of_le_one_right (by norm_num) hε)) hU
  have hsum : (∑ i ∈ A ∪ I, |v i t|) + (∑ i ∈ A ∩ I, |v i t|) =
      (∑ i ∈ A, |v i t|) + ∑ i ∈ I, |v i t| := sum_union_inter
  have hnn : 0 ≤ ∑ i ∈ A ∩ I, |v i t| := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h₁,h₂,hsum,hnn]

theorem tail_rate (hR : 0 < R) (ha : 0 < a)
    (hf : ∀ i ∈ I, i.1 ∈ F)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ (freq R a j)⁻¹ * freq R a i.1)
    {t : ℝ} (hv : ∀ i ∈ I, |v i t| ≤ U * cutoff α S i.1) :
    |rate I d v t| ≤ passiveTail a R α (8*U^2) S j F := by
  have hq := (freq_pos hR ha j).le
  have h (l : ℕ) : 0 ≤ freq R a l * cutoff α S l ^ 2 :=
    mul_nonneg (freq_pos hR ha l).le (sq_nonneg _)
  rw [abs_of_nonneg (rate_nonneg (fun i hi => (hd i hi).1) v t),rate]
  have hi (i : Label) (hi : i ∈ I) :
      d i * v i t ^ 2 ≤ ((freq R a j)⁻¹ * U^2) * (freq R a i.1 * cutoff α S i.1^2) := by
    rw [← sq_abs (v i t)]
    exact (mul_le_mul (hd i hi).2 (pow_le_pow_left₀ (abs_nonneg _) (hv i hi) 2)
      (sq_nonneg _) ((hd i hi).1.trans (hd i hi).2)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hi) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_labels _ h hf)
    (by positivity : 0 ≤ (freq R a j)⁻¹ * U^2)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by unfold passiveTail; ring)

theorem tail (hR : 0 < R) (ha : 0 < a) (hf : ∀ i ∈ I, i.1 ∈ F)
    (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ (freq R a j)⁻¹ * freq R a i.1)
    (hD : D ∈ Set.Icc 0 T)
    (hv : ∀ t ∈ Set.Icc 0 D, ∀ i ∈ I, |v i t| ≤ U * cutoff α S i.1) :
    |loss I d v 0 D| ≤ passiveTail a R α (8*U^2*T) S j F := by
  have hr := tail_rate hR ha hf hd (hv 0 ⟨le_rfl,hD.1⟩)
  unfold loss
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := D) (C := passiveTail a R α (8*U^2) S j F) (f := rate I d v)
    (by
      intro t ht
      rw [Set.uIoc_of_le hD.1] at ht
      exact (Real.norm_eq_abs _).trans_le (tail_rate hR ha hf hd (hv t (Set.Ioc_subset_Icc_self ht))))
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hD.1] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hD.2 ((abs_nonneg _).trans hr)).trans_eq
    (by unfold passiveTail; ring))

end Kirchhoff.Unified.Stage.Loss
