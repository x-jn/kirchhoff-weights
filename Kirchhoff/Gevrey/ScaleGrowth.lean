module

public import Kirchhoff.Gevrey.ScaleMode

@[expose] public section

/-!
# Cumulative growth up to a prescribed generation

The geometric lower ratio of the unrounded clock allows the complete
past to be charged to the target wait. The estimate also covers starting
times in the interior of an earlier generation.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (start)
open Terminal (packet)
open FixedTerminal (Approximation)
open Cascade.Trial.ArcTable (fixedUpper)
open scoped Topology

variable {β E a U R u D t : ℝ} {L : Shift} {P : Approximation β E} {w : P.Trajectory}
  {d : ℕ → ℝ} {j J W : ℕ}

/-- Clock before rounding to an integer. -/
def raw (a : ℝ) (L : Shift) (J j : ℕ) := (J:ℝ)^2 * a^j * FarSum.profile L j

theorem raw_pos (ha : 1 < a) (hL : 0 < L.x) (hJ : 1 ≤ J) (j : ℕ) : 0 < raw a L J j := by
  have ha' := zero_lt_one.trans ha
  have hJ' : 0 < J := hJ
  unfold raw FarSum.profile
  positivity

theorem raw_inc (ha : 1 < a) (hL : 0 < L.x) (J j : ℕ) :
    (ratio a L - 1) * raw a L J j ≤ raw a L J (j+1) - raw a L J j := by
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left (ratio_step ha hL j) (sq_nonneg (J:ℝ))]

theorem H_tendsto (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1) (hJ : 1 ≤ J) :
    Tendsto (H a L J) atTop atTop := by
  have hJ' : 0 < J := hJ
  exact tendsto_atTop_mono (H_ratio_lower ha hL J)
    ((tendsto_pow_atTop_atTop_of_one_lt hg).const_mul_atTop (by positivity))

/-- An unscaled generation length times its effective frequency is
bounded by the increment of a fixed multiple of the raw clock. -/
theorem time_loss (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hD : 0 < D)
    (hd : ∀ j, d j ≤ fixedUpper (H a L J) W a R u j) :
    ∃ C > 0, ∀ j, D * a^j * d j ≤ C * raw a L J (j+1) - C * raw a L J j := by
  have ha' := zero_lt_one.trans ha
  have hJ' : 0 < J := hJ
  let K := D * timeHi J W a L R u / ((J:ℝ)^2 * L.x^L.p)
  have hK : 0 < K := by unfold K timeHi; positivity
  have hq : 0 < ratio a L - 1 := sub_pos.mpr hg
  refine ⟨K / (ratio a L - 1), div_pos hK hq, ?_⟩
  intro j
  have hb := (time_envelopes ha hL hg hJ hR zero_lt_one hu W j).2
  apply (mul_le_mul_of_nonneg_left ((hd j).trans hb) (by positivity : 0 ≤ D * a^j)).trans
  rw [← mul_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left (raw_inc ha hL J j)
    (by positivity : 0 ≤ K / (ratio a L - 1)))
  rw [← mul_assoc _ (ratio a L - 1), div_mul_cancel₀ _ hq.ne']
  unfold K raw FarSum.profile
  rw [Real.div_rpow hL.le (by positivity)]
  exact le_of_eq (by field_simp)

/-- The forward energy gain from any preterminal time to the beginning
of generation j costs at most exp(C Hⱼ), also for the active modes. -/
theorem Timed.growth (h : Timed w d) (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hu : 0 < u) (hU : 0 < U)
    (hhi : P.hi = fixedUpper (H a L J) W a R u)
    (hf : ∀ j n, n ∈ packet P.slot j → freq n ≤ U * a^j) :
    ∃ C > 0, ∀ (t : ℝ) (j n : ℕ), 0 ≤ t → t ≤ start d j →
      mode w n (start d j) ≤ mode w n t * exp (C * H a L J j) := by
  obtain ⟨D, hD, hslope⟩ := h.slope_bound ha hU hf
  have hd (j : ℕ) : d j ≤ fixedUpper (H a L J) W a R u j := by
    rw [← hhi]
    exact (h.bounds j).2
  obtain ⟨C, hC, hstep⟩ := time_loss ha hL hg hJ hR hu (div_pos hD P.hβ.1) hd
  refine ⟨C, hC, ?_⟩
  intro t j n ht hj
  have h0 := mode_nonneg w n t
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (H_lower a L J j) hC.le)) h0)
  change mode w n (start d j) ≤ mode w n t * exp (C * raw a L J j)
  induction j with
  | zero =>
    rw [Duration.start_zero] at hj ⊢
    rw [le_antisymm hj ht]
    exact le_mul_of_one_le_right (mode_nonneg ..)
      (Real.one_le_exp_iff.mpr (mul_nonneg hC.le (raw_pos ha hL hJ _).le))
  | succ j ih =>
    have hu' := hstep j
    rcases le_total t (start d j) with hprev | hnow
    · have hm : start d j ∈ Icc (start d j) (start d (j+1)) := by
        rw [Duration.start_succ]
        exact ⟨le_rfl, le_add_of_nonneg_right ((P.lo_pos j).le.trans (h.bounds j).1)⟩
      apply (h.step_growth ha hD hslope n hm).trans
      apply (mul_le_mul_of_nonneg_right (ih hprev) (Real.exp_pos _).le).trans
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) h0
    · apply (h.step_growth ha hD hslope n (j := j) (show t ∈ Icc _ _ from ⟨hnow, hj⟩)).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (hu'.trans (sub_le_self _ (mul_nonneg hC.le (raw_pos ha hL hJ _).le)))) h0

#print axioms time_loss
#print axioms Timed.growth

end Kirchhoff.Gevrey.Scale
