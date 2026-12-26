module

public import Unified.StageRows
public import Unified.StageMoments
public import Damping.ExtensionLoss

@[expose] public section

/-!
# The energy estimate on a whole extension

The leading term has a constant A independent of the two box radii.
B and C may depend on those radii. Only the threshold for R uses B and C.
The result holds for all prefixes and every choice of the finite set
of recent passive generations. The cuts can be chosen anywhere.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Damping.Waits Finset Real Filter
open Damping.Extension (energyRadius long_wait_le_label passive_loss_sum energy_box cutDistance
  cut_exp_sum update)
open scoped Topology

/-- C₄ in §7. The factor 2 counts the two readings of distance zero. -/
def energyCap (a A μ : ℝ) : ℝ := energyRadius a A (2 * (1 - exp (-μ))⁻¹)

def passiveTail (a R α C : ℝ) (S : ℕ → ℝ) (j : ℕ) (F : Finset ℕ) : ℝ :=
  C * (freq R a j)⁻¹ * ∑ l ∈ F, freq R a l * cutoff α S l ^ 2

structure EnergyReady (a R α : ℝ) (U S H : ℕ → ℝ) (K W : ℕ) (B C : ℝ) : Prop
    extends Ready a R α U S H K where
  Bnonneg : 0 ≤ B
  Cnonneg : 0 ≤ C
  old_small : B * (count W * total a R U H * a ^ 2) ≤ 1/2
  new_small : B * (amplitude a α W * total a R U H) ≤ 1/2
  recent_small : ∀ F : Finset ℕ, C * (5 + (W:ℝ)) * a ^ (K+3) *
    ∑ l ∈ F, freq R a l ^ 2 * cutoff α S l ^ 2 ≤ 1/2

variable {a R α μ A B C : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ} {K W M N c s : ℕ}
    {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {F : Finset ℕ}

theorem Family.energy_ready (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (K W : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop, EnergyReady a R α (𝒰 R) (𝒮 R) (ℋ R) K W B C := by
  have ha := zero_lt_one.trans h.growth
  have ho := ((h.total_tendsto.const_mul (count W)).mul_const (a^2)).const_mul B
  have hn := (h.total_tendsto.const_mul (amplitude a α W)).const_mul B
  rw [mul_zero,zero_mul,mul_zero] at ho
  rw [mul_zero,mul_zero] at hn
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have ht := h.small_moment hα 2 (show 0 < ((2:ℕ):ℝ) by norm_num)
    (show 0 ≤ C * (5 + (W:ℝ)) * a ^ (K+3) by positivity) hhalf
  filter_upwards [h.ready hα K, ho.eventually_le_const hhalf, hn.eventually_le_const hhalf,
    ht] with R t hu hv hw
  exact ⟨t,hB,hC,hu,hv,by simpa only [moment, Real.rpow_natCast] using hw⟩

namespace EnergyReady

variable (h : EnergyReady a R α U S H K W B C)
include h

theorem row_small (hp : Allowed S H W p) (M : ℕ) :
    B * row a R α U S H p K M ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left ((h.row_le hp M).trans
    (mul_le_mul_of_nonneg_left (h.term_le _) (amplitude_pos h.growth h.alpha W).le))
    h.Bnonneg).trans h.new_small

theorem sum_small (hp : Allowed S H W p) (hN : N ≤ middle S H p (M+1)) :
    B * ∑ u ∈ Ico (middle S H p M) N, weight a R α U S H p K M u ≤ 1/2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.Bnonneg) (h.row_small hp M)
  exact sum_le_sum_of_subset_of_nonneg (fun u hu => mem_range.mpr
    (Nat.lt_succ_of_le ((mem_Ico.mp hu).2.le.trans hN))) (fun _ _ _ => (h.weight_pos ..).le)

theorem tail_small (hp : Allowed S H W p) (hN : N ≤ middle S H p (M+1))
    (hF : ∀ l ∈ F, M/4 ≤ l+K+2) :
    ∑ _ ∈ Ico (middle S H p M) N, passiveTail a R α C S (M/4) F ≤
      err U R a (M/4) / 2 := by
  have hc : ((N-middle S H p M : ℕ) : ℝ) ≤ (5 + (W:ℝ)) * H (M/4+1) := by
    rw [middle_succ] at hN
    exact (Nat.cast_le.mpr (by omega)).trans (h.edge_bound hp M).2
  have hr (l) (hl : l ∈ F) : H (M/4+1) ≤ a ^ (K+3) * freq R a l :=
    long_wait_le_label (K := K) h.rpos.le h.growth.le (h.long_le h.small _)
      (by have := hF l hl; omega)
  refine (passive_loss_sum (ε := cutoff α S) h.Cnonneg (pow_nonneg h.apos.le (K+3))
    (by positivity) (fun l _ => (freq_pos h.rpos h.apos l).le)
    (freq_pos h.rpos h.apos (M/4)) (clock_le_err h.rpos h.growth h.one _) hc hr).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.recent_small F) (h.errpos _).le).trans_eq (by ring)

end EnergyReady

/-- One old and one new single-step estimate suffice. The passive
factor in the second line accounts for all recent labels. -/
def LossComparison (a R α μ A B C : ℝ) (U S H : ℕ → ℝ) (p : ℕ → ℕ)
    (K M N c : ℕ) (F : Finset ℕ) (loss model : ℕ → ℝ) : Prop :=
  (∀ u < middle S H p M, |loss u - model u| ≤
    B * (radius a R U S H p u * weight a R α U S H p K M u)) ∧
  (∀ u ∈ Ico (middle S H p M) N, |loss u - model u| ≤
    A * err U R a (M/4) * exp (-μ * (cutDistance c u : ℝ)) +
    B * err U R a (M/4) * weight a R α U S H p K M u + passiveTail a R α C S (M/4) F)

theorem EnergyReady.bound (h : EnergyReady a R α U S H K W B C)
    (hp : Allowed S H W p) (hm : middle S H p M ≤ N) (hN : N ≤ middle S H p (M+1))
    (hF : ∀ l ∈ F, M/4 ≤ l+K+2) (hA : 0 ≤ A) (hμ : 0 < μ)
    {loss model : ℕ → ℝ} (hsingle : LossComparison a R α μ A B C U S H p K M N c F loss model)
    (E : ℝ) (hs : s ≤ N) :
    |update E loss s - update E model s| ≤ energyCap a A μ * weight a R α U S H p K M s := by
  have ht : 0 < 1 - exp (-μ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ))
  have hw := h.weight_le (hm.trans hN)
  have hm' : weight a R α U S H p K M (middle S H p M) ≤ 2 * err U R a (M/4) := by
    simpa only [radius, nodeGen_middle] using hw
  exact energy_box (d := fun u => exp (-μ * (cutDistance c u : ℝ)))
    (tail := fun _ => passiveTail a R α C S (M/4) F)
    h.growth.le hA (by positivity) h.Bnonneg (h.errpos _).le hm
    (fun _ _ => (h.weight_pos ..).le) hsingle.1
    (fun _ hu => h.history hp (hu.trans (hm.trans hN))) h.old_small hsingle.2
    (cut_exp_sum _ _ hμ) (h.sum_small hp hN) (h.tail_small hp hN hF) hm'
    (fun _ hu hv => h.after hu (hv.trans hN)) E hs

end Kirchhoff.Unified.Stage
