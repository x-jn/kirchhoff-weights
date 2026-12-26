module

public import Unified.StageAppend
public import Unified.StageEnergy
public import Unified.StageSmall

@[expose] public section

/-!
# The final edge of an old future solution

The flight has zero cut distance. Its coefficient is therefore covered
by the same summable envelope as the return errors. This argument also
handles the case where the last node changes generation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Real Finset Damping.Waits
open Damping.Extension (cutDistance cut_exp_sum)
open Cascade.Directions
open Weights.Phase (ProductBound)

def envelope (A B μ : ℝ) (c : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  A * exp (-μ * (cutDistance c i : ℝ)) + B * w i

def edgeCost (A μ : ℝ) := A * (2 * (1 - exp (-μ))⁻¹) + 1

theorem edgeCost_nonneg {A μ : ℝ} (hA : 0 ≤ A) (hμ : 0 < μ) : 0 ≤ edgeCost A μ := by
  have he : 0 < 1 - exp (-μ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ))
  unfold edgeCost
  positivity

variable {a R α μ A B C F P : ℝ} {V S H : ℕ → ℝ} {K W M l c j N : ℕ} {p : ℕ → ℕ}

theorem EnergyReady.envelope_sum (h : EnergyReady a R α V S H K W B C) (hp : Allowed S H W p)
    (hA : 0 ≤ A) (hμ : 0 < μ) (c : ℕ) (hj : j ≤ middle S H p (M+1)) :
    ∑ i ∈ Ico (middle S H p M) j,
      envelope A B μ c (weight a R α V S H p K M) i ≤ edgeCost A μ := by
  unfold envelope edgeCost
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (cut_exp_sum _ _ hμ) hA)
    ((h.sum_small hp hj).trans (by norm_num))

theorem Schedule.cost_sqrt (h : Schedule a R V S H) (hα : 0 < α) (l : ℕ) :
    exp (α/16*S l) ≤ (√(cutoff α S l))⁻¹ := by
  rw [cutoff,← Real.exp_half,← Real.exp_neg,exp_le_exp]
  linarith only [mul_nonneg hα.le (zero_le_one.trans (h.Sle l))]

theorem EnergyReady.append_update (h : EnergyReady a R α V S H K W B C)
    (hp : Allowed S H W p) (hN : N ≤ middle S H p (M+1)) (hm : middle S H p M ≤ j)
    (hj : j ≤ N) (hA : 0 ≤ A) (hμ : 0 < μ) (hF : 0 ≤ F) (hP : 0 ≤ P)
    (hsmall : a * (2 + F*P*edgeCost A μ) * (freq R a l * cutoff α S l) ≤ 1)
    {T U : ℕ → Op} {d : ℕ → ℝ} {x : ℕ → Plane} {s : ℕ} {Q : Op} {v : Plane} {y : Pair}
    (hT : ∀ i, (T i).det = 1)
    (hd : ∀ i ∈ Ico (middle S H p M) N, 0 ≤ d i)
    (hprod : ProductBound T (middle S H p M) N (exp (α/16*S l)))
    (hx : ∀ i ∈ Ico (middle S H p M) N, x (i+1) = U i (x i))
    (hmodel : ∀ i ∈ Ico (middle S H p M) N, ‖x i‖ ≤ P * cutoff α S l ^ 3)
    (hdiff : ∀ i ∈ Ico (middle S H p M) N, ‖Passive.physical T d i-U i‖ ≤
      F * freq R a l * err V R a (M/4) * envelope A B μ c (weight a R α V S H p K M) i)
    (hinit : ‖Passive.update T d s Q v y (middle S H p M) - x (middle S H p M)‖ ≤
      cutoff α S l ^ 2 * weight a R α V S H p K M (middle S H p M)) :
    ‖Passive.update T d s Q v y j - x j‖ ≤ √(cutoff α S l) * weight a R α V S H p K M j := by
  have hsub (i : ℕ) (hi : i ∈ Ico (middle S H p M) j) : i ∈ Ico (middle S H p M) N :=
    mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le hj⟩
  have ht : ProductBound T (middle S H p M) j (√(cutoff α S l))⁻¹ :=
    fun i n hi hin => (hprod i n hi (hin.trans hj)).trans (h.cost_sqrt h.alpha l)
  have hr := h.weight_le (hm.trans (hj.trans hN))
  rw [radius,nodeGen_middle] at hr
  exact Passive.append (x := Passive.update T d s Q v y) hm ht (fun i hi => hd i (hsub i hi))
    (fun _ _ => Passive.update_succ hT ..) (fun i hi => hx i (hsub i hi)) hinit
    (fun i hi => hmodel i (hsub i hi)) (fun i hi => hdiff i (hsub i hi))
    (h.envelope_sum hp hA hμ c (hj.trans hN)) (cutoff_pos ..) (cutoff_le_one h.toReady.toSchedule h.alpha l)
    (h.scale.trans (le_freq h.rpos.le h.growth.le l)) (h.errpos _).le hr (h.after hm (hj.trans hN))
    (h.weight_pos ..).le hF hP (edgeCost_nonneg hA hμ) hsmall

end Kirchhoff.Unified.Stage
