module

public import Unified.ForecastProduct
public import Unified.StageZetaFuture
public import Unified.StageNorm
public import Unified.StageMoments
public import Weights.OldPlane

@[expose] public section

/-!
# The old terminal pairs

Start with the physical solution on a passive future, the prepared
line at removal, and the endpoint bound from the external coordinate.
Recover its scalar amplitude and use the normalized future estimate
all the way to the old terminal node, including a truncated band.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade.Directions Cascade.Products Stage Damping.Waits Real Filter
open Stage.Passive (FutureData LabelClock)
open Weights.Phase (travel)
open Weights.Old (length length_asPair)

variable {T : ℕ → Op} {D g : ℕ → ℝ} {v : Plane} {x : ℕ → Plane} {y : Pair}
    {s t j m l K W : ℕ} {a R α β γ d A B c C E M : ℝ} {U S H : ℕ → ℝ}
    {p : ℕ → ℕ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem removed_size (ht : FutureData T D g v s t m B c α (S l))
    (r : LabelClock a R α β γ U S H p K W l d)
    (u : Stage.Passive.Scale A B c C (freq R a l))
    (hconst : B/c ≤ exp (α/16*S 0)) (hst : s ≤ t) (hj : s ≤ j) (hm : j ≤ m)
    (hv : ‖v‖ = 1) (hy : ‖y‖ ≤ E * cutoff α S l ^ 4)
    (hline : asPair.symm y ∈ line (adjugate (travel T s t)) v)
    (hend : x s = asPair.symm y)
    (hsteps : ∀ i ∈ Finset.Ico s m, x (i+1) =
      Stage.Passive.physical T (exponent a R β γ S H p D) i (x i)) :
    length (asPair (x j)) ≤ 2 * E * √(cutoff α S l) * cutoff α S l ^ 3 := by
  have hdet : (adjugate (travel T s t)).det = 1 :=
    (det_adjugate _).trans (segment_det_one ht.det s (t-s))
  have hrec := Stage.Passive.recover (s := j) ht.det hdet hv hline hend
    (d := exponent a R β γ S H p D) (fun i hi hi' => hsteps i (Finset.mem_Ico.mpr (by omega)))
  rw [length_asPair,hrec]
  refine (Stage.Passive.update_norm_le hv hy (ht.bound r u hconst hst hj hm)).trans_eq ?_
  have hε := cutoff_pos α S l
  have hp := Real.sqrt_pos.mpr hε
  rw [← div_eq_mul_inv,div_eq_iff hp.ne']
  calc
    _ = 2 * E * cutoff α S l * cutoff α S l ^ 3 := by ring
    _ = _ := by nth_rw 1 [← Real.sq_sqrt hε.le]; ring

/-- Absorb the endpoint and two-mark constants uniformly in the label. -/
theorem family_size (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hM : 0 ≤ M) (hE : 0 ≤ E) :
    ∀ᶠ R : ℝ in atTop, ∀ l (z : ℝ × ℝ),
      length z ≤ 2 * E * √(cutoff α (𝒮 R) l) * cutoff α (𝒮 R) l ^ 3 →
      multiplier M * length z ≤ cutoff α (𝒮 R) l ^ 3 := by
  have hm := multiplier_nonneg hM
  filter_upwards [h.absorb hα 0 (show (0:ℝ) < 1/2 by norm_num)
    (show 0 ≤ multiplier M * (2*E) by positivity) zero_lt_one] with R hr
  intro l z hz
  refine (mul_le_mul_of_nonneg_left hz hm).trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_of_le_one_left (pow_nonneg (cutoff_pos ..).le _)
  simpa only [pow_zero,one_mul,Real.sqrt_eq_rpow] using hr l

end Kirchhoff.Unified.Forecast
