module

public import Unified.StageLossOverlap
public import Damping.ArcsTransmission

@[expose] public section

/-!
# The actual operator against an ideal period of a different length

The two coefficient paths need only agree up to their tested stops.
All comparisons are made with the same physical drag. Only the true
overlap is charged for the coefficient error.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade.Directions Damping.Arcs Real Set

variable {H D E U T ρ k e : ℝ} {c b : ℝ → ℝ}

/-- A common operator bound independent of the two durations. -/
def price (U T : ℝ) := U^2*T + (1+T+2)*U

theorem factor_stop (hH : 0 ≤ H) (hD : D ≤ H) : factor H D ≤ factor H H := by
  unfold factor
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hD (sq_nonneg _))) (by positivity)

theorem first_stop (h : Control H D c) (h' : Control H E b)
    (hc : Continuous c) (hb : Continuous b)
    (hd : 0 ≤ ρ*k) (hk : |k| ≤ 1) (hde : D ≤ E)
    (hs : E ≤ H) (ht : H ≤ T) (hu : factor H H ≤ U)
    (he : |D-E| ≤ e) (hδ : ∀ t ∈ Icc 0 D, |c t - b t| ≤ e) :
    ‖Oop k c ρ D - Oop k b ρ E‖ ≤ price U T * |ρ| * e := by
  have he₀ := (abs_nonneg _).trans he
  have hd₀ := right_mem_Icc.mpr h.time
  have ha : D ∈ Icc 0 E := ⟨h.time,hde⟩
  have h₁ := h.original_compare (Loss.shorten h' ha) hc hb
    (rfl : ρ*k = ρ*k) (rfl : ρ*k = ρ*k) hd hd he₀ hδ hd₀ hd₀
  have h₂ := h'.original_compare h' hb hb (rfl : ρ*k = ρ*k) (rfl : ρ*k = ρ*k)
    hd hd (le_refl 0) (fun _ _ => by simp) ha (right_mem_Icc.mpr h'.time)
  simp only [origDiff,sub_self,abs_zero,zero_mul,mul_zero,add_zero,zero_add] at h₁ h₂
  have hp := h.pos
  have hD := h.time
  have hE := h'.time
  have hT := hp.le.trans ht
  have hU := (factor_nonneg hp.le _).trans hu
  have hf := factor_nonneg hp.le D
  have hg := factor_nonneg hp.le E
  have hf' := (factor_stop hp.le (hde.trans hs)).trans hu
  have hg' := (factor_stop hp.le hs).trans hu
  have hD' := (hde.trans hs).trans ht
  have h₃ : |ρ*k| ≤ |ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hk
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Oop k b ρ D) _).trans
    ((add_le_add h₁ h₂).trans ?_)
  calc
    _ ≤ U^2 * T * (|ρ| * e) + (|ρ| * (1+T) + 2 * |ρ|) * U * e := by gcongr
    _ = _ := by unfold price; ring

theorem original_stops (h : Control H D c) (h' : Control H E b)
    (hc : Continuous c) (hb : Continuous b)
    (hd : 0 ≤ ρ*k) (hk : |k| ≤ 1)
    (hs : D ≤ H) (hs' : E ≤ H) (ht : H ≤ T) (hu : factor H H ≤ U)
    (he : |D-E| ≤ e) (hδ : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 E → |c t-b t| ≤ e) :
    ‖ofPairOp (Oop k c ρ D) - ofPairOp (Oop k b ρ E)‖ ≤ 2 * price U T * |ρ| * e := by
  rw [← map_sub]
  refine (ofPairOp_bound _).trans ?_
  rw [mul_assoc (2:ℝ) (price U T) |ρ|,mul_assoc (2:ℝ) (price U T * |ρ|) e]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_total D E with hde|hde
  · exact first_stop h h' hc hb hd hk hde hs' ht hu he
      (fun t ht => hδ t ht (Icc_subset_Icc_right hde ht))
  rw [norm_sub_rev]
  exact first_stop h' h hb hc hd hk hde hs ht hu ((abs_sub_comm ..).trans_le he)
    (fun t ht => (abs_sub_comm ..).trans_le (hδ t (Icc_subset_Icc_right hde ht) ht))

end Kirchhoff.Unified.Stage.Passive
