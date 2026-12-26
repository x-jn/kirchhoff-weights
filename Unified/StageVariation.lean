module

public import Unified.StageRows
public import Unified.StageMoments

@[expose] public section

/-!
# Accumulation of input differences

At a switch reading use the larger of the two discrepancies. In the
common part of two complete bands every displacement is of order δ.
Outside a future band the duration estimate uses the local factor rᵢ.
Both sums below are uniform in the integer waits and the stage.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Real Finset Filter

def earlyCost (a C : ℝ) (K W : ℕ) := 2 * C * a^(K+1) * count W

def lateCost (a C : ℝ) (W : ℕ) := C * count W * a^2

variable {a R α C : ℝ} {V S H Δ : ℕ → ℝ} {p : ℕ → ℕ} {K W M l s t : ℕ} {F : Finset ℕ}

namespace Schedule

theorem radius_finset (h : Schedule a R V S H) (hp : Allowed S H W p) (F : Finset ℕ) :
    ∑ i ∈ F, radius a R V S H p i ≤ count W * total a R V H :=
  node_sum_le_finset (J := nodeGen S H p) (w := err V R a) (H := H) (C := count W)
    (nodeGen_count h.Sle h.Smono h.Hmono h.upper hp F)
    (fun j => (h.errpos j).le) h.finite_shift

theorem one_le_cost (h : Schedule a R V S H)
    (hs : s ≤ middle S H p (4*(l+K+1))) :
    1 ≤ (a^(K+1) * freq R a l) * radius a R V S H p s := by
  have hn := nodeGen_mono S H p hs
  rw [nodeGen_middle,show 4*(l+K+1)/4 = l+(K+1) by omega] at hn
  have hf := freq_mono h.rpos.le h.growth.le hn
  rw [freq_add,mul_comm] at hf
  rw [radius,err,← mul_div_assoc,le_div_iff₀ (freq_pos h.rpos h.apos _),one_mul]
  exact hf.trans (le_mul_of_one_le_right ((freq_pos h.rpos h.apos _).le.trans hf) (h.one _))

end Schedule

namespace Ready

theorem early (h : Ready a R α V S H K) (hp : Allowed S H W p) (hC : 0 ≤ C)
    (hl : l+K+3 ≤ M/4) (hF : ∀ i ∈ F, i ≤ middle S H p (4*(l+K+1)))
    (hΔ : ∀ i ∈ F, Δ i ≤ C * weight a R α V S H p K M i) :
    ∑ i ∈ F, Δ i ≤ earlyCost a C K W * freq R a l * delta α S K M := by
  let B := (C * (2 * delta α S K M)) * (a^(K+1) * freq R a l)
  have hf := freq_pos h.rpos h.apos l
  have ha := h.apos
  have hd := delta_pos α S K M
  calc
    _ ≤ ∑ i ∈ F, B * radius a R V S H p i := by
      refine sum_le_sum fun i hi => (hΔ i hi).trans ?_
      unfold B
      rw [mul_assoc (C * _)]
      exact (mul_le_mul_of_nonneg_left (h.old hp hl (hF i hi)) hC).trans
        (le_mul_of_one_le_right (by positivity) (h.one_le_cost (hF i hi)))
    _ ≤ B * count W := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((h.radius_finset hp F).trans
        (mul_le_of_le_one_right (count_nonneg W) h.small)) (by unfold B; positivity)
    _ = _ := by unfold B earlyCost; ring

theorem late (h : Ready a R α V S H K) (hp : Allowed S H W p) (hC : 0 ≤ C)
    (hs : s ≤ middle S H p (M+1)) (hF : ∀ i ∈ F, i < s)
    (hΔ : ∀ i ∈ F, Δ i ≤ C * weight a R α V S H p K M i) :
    ∑ i ∈ F, radius a R V S H p i * Δ i ≤
      lateCost a C W * total a R V H * weight a R α V S H p K M s := by
  calc
    _ ≤ ∑ i ∈ F, C * (radius a R V S H p i * weight a R α V S H p K M i) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hΔ i hi) (h.radius_pos _ _).le
    _ ≤ C * ∑ i ∈ range s, radius a R V S H p i * weight a R α V S H p K M i := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (hF i hi))
        (fun _ _ _ => mul_nonneg (h.radius_pos ..).le (h.weight_pos ..).le)) hC
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h.history hp hs) hC).trans_eq
      (by unfold lateCost; ring)

theorem both (h : Ready a R α V S H K) (hp : Allowed S H W p) (hC : 0 ≤ C)
    (hl : l+K+3 ≤ M/4) (hs : s ≤ middle S H p (M+1))
    {E : Finset ℕ} (hE : ∀ i ∈ E, i ≤ middle S H p (4*(l+K+1))) (hF : ∀ i ∈ F, i < s)
    (hΔ : ∀ i ∈ E ∪ F, Δ i ≤ C * weight a R α V S H p K M i) :
    (∑ i ∈ E, Δ i) + ∑ i ∈ F, radius a R V S H p i * Δ i ≤
      (earlyCost a C K W + lateCost a C W) * freq R a l * weight a R α V S H p K M s := by
  rw [add_mul,add_mul]
  have hf := h.scale.trans (le_freq h.rpos.le h.growth.le l)
  have ha := h.apos
  refine add_le_add ((h.early hp hC hl hE (fun i hi => hΔ i (mem_union_left _ hi))).trans ?_)
    ((h.late hp hC hs hF (fun i hi => hΔ i (mem_union_right _ hi))).trans ?_)
  · exact mul_le_mul_of_nonneg_left (h.delta_le ..)
      (by have := zero_le_one.trans hf; unfold earlyCost count; positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.small.trans hf) (by unfold lateCost count; positivity))
    (h.weight_pos ..).le

end Ready
end Kirchhoff.Unified.Stage
