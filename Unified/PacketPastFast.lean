module

public import Unified.PacketPastJump

@[expose] public section

/-!
# Fast products compared with a continuous old path

All constants are uniform in the number of joins. Derivative jumps
are paid with the same summable inverse ratios as the interiors.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Waits Kirchhoff.Unified.Stage
open Kirchhoff.Cascade.Products
open Kirchhoff.Weights.Old (Controlled Period)
open Finset Real Filter

variable {a R c ω M k : ℝ} {U S H : ℕ → ℝ} {p : ℕ → ℕ}
variable {W j s t u l K : ℕ} {A : ℕ → Arc}

variable {P : ℕ → Period} {E : ℕ → ℝ}

theorem near_past (hw : Schedule a R U S H)
    (hp : ∀ m, incoming S H m ≤ p m ∧ p m ≤ incoming S H m + W)
    (hW : (W:ℝ)+1 ≤ S 0) (hl : K < l) (hK : 1 ≤ K) (hc : 0 < c)
    (hM : 1 ≤ M) (hk : |k| ≤ 1) (hf : Arc.threshold (2*M) ≤ c*a^K)
    (hω : c * freq R a l ≤ ω) (hend : t ≤ middle S H p (4*(l-K))) (hst : s ≤ t)
    (ha : ∀ u ∈ Ico s t, (A u).Valid M k)
    (hx : ∀ u ∈ Ico s t, Period.Close (P u) (A u).period (E u))
    (hj : ∀ u, s ≤ u → u+1 < t → (P u).curve 1 = (P (u+1)).curve 0)
    (he : 2 * ∑ u ∈ Ico s t, E u ≤ 1) :
    Controlled (pastConst (2*M) a c * Real.exp (pastConst (2*M) a c * a⁻¹^K * H (l-1)))
      (segment (Arc.step A (ratio R a ω S H p) k) s (t-s)) := by
  have h₀ := zero_lt_one.trans_le hM
  have h₂ : 0 < 2*M := by positivity
  have hm := inverse_ratio_sum hw hp hW hl hK hc hω hend s
  have hfast (u : ℕ) (hu : u ∈ Ico s t) :=
    (Arc.threshold_twice h₀).trans (hf.trans (ratio_lower hw hl hc hω hend
      (mem_Ico.mp hu).2))
  have hρ := fun u hu => (Arc.threshold_pos h₀).trans_le (hfast u hu)
  have hcost := Arc.total_near hM hx hj ha hρ he
  have ht := Arc.fast_product hM hk hst ha hfast
  refine ht.mono ?_
  calc
    _ ≤ pastPrefactor (2*M) * Real.exp (pastRate (2*M) a c * a⁻¹^K * H (l-1)) := by
      rw [pastPrefactor, mul_assoc (32*(2*M)), ← Real.exp_add]
      refine mul_le_mul (by linarith only [h₀]) ?_ (Real.exp_pos _).le (by positivity)
      rw [Real.exp_le_exp]
      have hEq : Arc.rate (2*M) * (24*H (l-1) * (a⁻¹^K/(c*(a-1)))) =
          2*(pastRate (2*M) a c * a⁻¹^K * H (l-1)) := by unfold pastRate; ring
      linarith only [mul_le_mul_of_nonneg_left hm (Arc.rate_nonneg h₂),hEq,hcost]
    _ ≤ _ := by
      apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le (pastConst_pos h₂ _ _).le
      have hpos := inv_pos.mpr hw.apos
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _)) (hw.Hnonneg _)

end Damping.Transfer

