module

public import Damping.TransferClock

@[expose] public section

/-!
# Cost of the early generations for a later label

The incoming long half belongs to the preceding generation. In the
far past all these arrivals occur at indices at most l-1. A single
geometric sum then gives the factor a^(-K)/(a-1).
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits
open Kirchhoff.Unified.Stage
open Finset Real

variable {a R c ω : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}
variable {W j s t u l K : ℕ}

def ratio (R a ω : ℝ) (S H : ℕ → ℝ) (p : ℕ → ℕ) (u : ℕ) :=
  ω / freq R a (nodeGen S H p u)

theorem freq_sum_exact (R a : ℝ) (n : ℕ) :
    (a-1) * (∑ j ∈ range n, freq R a j) = freq R a n - R := by
  induction n with
  | zero => simp [freq]
  | succ n ih => rw [sum_range_succ, mul_add, ih, freq_succ]; ring

theorem freq_sum (hR : 0 < R) (ha : 1 < a) (n : ℕ) :
    (∑ j ∈ range n, freq R a j) ≤ freq R a n / (a-1) := by
  rw [le_div_iff₀' (sub_pos.mpr ha), freq_sum_exact]
  exact sub_le_self _ hR.le

theorem ratio_lower (hw : Schedule a R U S H) (hl : K < l) (hc : 0 < c)
    (hω : c*freq R a l ≤ ω) (hend : t ≤ middle S H p (4*(l-K))) (hut : u < t) :
    c * a^K ≤ ratio R a ω S H p u := by
  have hj := nodeGen_upper (hut.trans_le hend)
  have hf := freq_mono hw.rpos.le hw.growth.le
    (show nodeGen S H p u + K ≤ l by omega)
  rw [freq_add] at hf
  rw [ratio, le_div_iff₀ (freq_pos hw.rpos hw.apos _)]
  exact (show c * a^K * freq R a (nodeGen S H p u) =
      c * (freq R a (nodeGen S H p u) * a^K) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hf hc.le).trans hω)

theorem scaled_freq_sum (hw : Schedule a R U S H) (hl : K < l) (hc : 0 < c)
    (hω : c*freq R a l ≤ ω) :
    (∑ j ∈ range (l-K), freq R a j) / ω ≤ a⁻¹^K / (c * (a-1)) := by
  have hp := freq_pos hw.rpos hw.apos l
  have hq := freq_pos hw.rpos hw.apos (l-K)
  have hr := sub_pos.mpr hw.growth
  have ha := hw.apos
  have hωp := (mul_pos hc hp).trans_le hω
  refine (div_le_div_of_nonneg_right (freq_sum hw.rpos hw.growth (l-K)) hωp.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hc hp) hω).trans_eq ?_
  have he : freq R a l = freq R a (l-K) * a^K := by
    rw [← freq_add, Nat.sub_add_cancel hl.le]
  rw [he, inv_pow]
  field_simp

theorem inverse_ratio_sum (hw : Schedule a R U S H)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hl : K < l) (hK : 1 ≤ K) (hc : 0 < c)
    (hω : c * freq R a l ≤ ω) (hend : t ≤ middle S H p (4*(l-K))) (s : ℕ) :
    ∑ u ∈ Ico s t, (ratio R a ω S H p u)⁻¹ ≤
      24 * H (l-1) * (a⁻¹^K / (c*(a-1))) := by
  have hω' := (mul_pos hc (freq_pos hw.rpos hw.apos _)).trans_le hω
  have hm : ∀ u ∈ Ico s t, nodeGen S H p u ∈ range (l-K) :=
    fun _ hu => mem_range.mpr (nodeGen_upper ((mem_Ico.mp hu).2.trans_le hend))
  have hb := scaled_freq_sum hw hl hc hω
  have hd : 0 ≤ 24*H (l-1) := mul_nonneg (by norm_num) (hw.Hnonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hd)
  simp only [ratio, inv_div]
  rw [← sum_fiberwise_of_maps_to' hm (fun j => freq R a j / ω),
    Finset.sum_div, Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [sum_const, nsmul_eq_mul]
  have hj' := mem_range.mp hj
  have hcount := generation_count_uniform hw hp hW (Ico s t) j
  have hmon := hw.Hmono (show j+1 ≤ l-1 by omega)
  exact mul_le_mul_of_nonneg_right
    (hcount.trans (mul_le_mul_of_nonneg_left hmon (by norm_num)))
    (div_nonneg (freq_pos hw.rpos hw.apos _).le hω'.le)

end Damping.Transfer
