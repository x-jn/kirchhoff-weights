module

public import Damping.TransferPastClock
public import Damping.TransferFastProduct

@[expose] public section

/-!
# The far-past passive product

The frequency condition is checked at the lower edge of the
label's frequency window. All interior joins are included.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits Kirchhoff.Unified.Stage
open Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Old (Controlled)
open Finset Real Filter

variable {a R c ω M k : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}
variable {W j s t u l K : ℕ} {A : ℕ → Arc}

def pastPrefactor (M : ℝ) := 32*M * Real.exp (Arc.price M/2)

def pastRate (M a c : ℝ) := 12 * Arc.rate M / (c*(a-1))

def pastConst (M a c : ℝ) := max (pastPrefactor M) (pastRate M a c)

theorem pastConst_pos (hM : 0 < M) (a c : ℝ) : 0 < pastConst M a c :=
  lt_of_lt_of_le (by unfold pastPrefactor; positivity : 0 < pastPrefactor M) (le_max_left ..)

theorem eventually_fast (ha : 1 < a) (hc : 0 < c) (M : ℝ) :
    ∀ᶠ K : ℕ in atTop, 2 ≤ K ∧ Arc.threshold M ≤ c*a^K := by
  have h := tendsto_pow_atTop_atTop_of_one_lt ha
  filter_upwards [eventually_ge_atTop 2, h.eventually (eventually_ge_atTop (Arc.threshold M/c))]
    with K hK hf
  exact ⟨hK, (div_le_iff₀' hc).mp hf⟩

theorem far_past (hw : Schedule a R U S H)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hl : K < l) (hK : 1 ≤ K) (hc : 0 < c)
    (hM : 1 ≤ M) (hk : |k| ≤ 1) (hf : Arc.threshold M ≤ c*a^K)
    (hω : c * freq R a l ≤ ω) (hend : t ≤ middle S H p (4*(l-K))) (hst : s ≤ t)
    (ha : ∀ u ∈ Ico s t, (A u).Valid M k)
    (hj : ∑ u ∈ Ico s t, Arc.nodeLoss A (ratio R a ω S H p) t u ≤ 1) :
    Controlled (pastConst M a c * Real.exp (pastConst M a c * a⁻¹^K * H (l-1)))
      (segment (Arc.step A (ratio R a ω S H p) k) s (t-s)) := by
  have h₀ := zero_lt_one.trans_le hM
  have h₁ := Arc.rate_nonneg h₀
  have h₂ := Arc.price_nonneg h₀
  have hm := inverse_ratio_sum hw hp hW hl hK hc hω hend s
  have ht := Arc.fast_product hM hk hst ha (fun u hu =>
    hf.trans (ratio_lower hw hl hc hω hend (mem_Ico.mp hu).2))
  refine ht.mono ?_
  calc
    _ ≤ pastPrefactor M * Real.exp (pastRate M a c * a⁻¹^K * H (l-1)) := by
      rw [pastPrefactor, mul_assoc (32*M), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp, Arc.totalCost]
      have he : Arc.rate M * (24*H (l-1) * (a⁻¹^K/(c*(a-1)))) =
          2*(pastRate M a c * a⁻¹^K * H (l-1)) := by unfold pastRate; ring
      linarith only [mul_le_mul_of_nonneg_left hm h₁, he, mul_le_of_le_one_right h₂ hj]
    _ ≤ _ := by
      apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (pastConst_pos h₀ _ _).le
      have hpos := inv_pos.mpr hw.apos
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _)) (hw.Hnonneg _)

end Damping.Transfer
