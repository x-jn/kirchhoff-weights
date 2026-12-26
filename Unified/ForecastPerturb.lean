module

public import Unified.ForecastUndamped

@[expose] public section

/-!
# Operator estimates for a physical auxiliary period

These quantify the two one-step comparisons in Step 1 separately.
The product proof uses the conjugated elliptic form directly, so
it never has to iterate either comparison with a large prefactor.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Damping.Arcs Set Real

variable {ι : Type*} {p : Orbit ι} {ρ k M r : ℝ} {b : Scale ι} {ε : ι → ℝ} {i : ι}

def attenuationCost (M : ℝ) := 2 * factor M M ^ 2 * M + M * factor M M

theorem attenuationCost_nonneg (hm : 0 ≤ M) : 0 ≤ attenuationCost M := by
  have hf := factor_nonneg hm M
  unfold attenuationCost
  positivity

theorem advance_eq_original (p : Orbit ι) (ρ k : ℝ) :
    advance ρ k p.period = Oop k p.coeff ρ p.duration := by
  unfold advance Oop
  rw [neg_mul]
  rfl

theorem advance_change (h : Data b M r ε) (hp : p.Regular M) (hi : i ∈ b.old) :
    ‖advance (b.ρ i) (b.tilt i) p.period - 1‖ ≤ changeCap M * b.ρ i := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (changeCap_nonneg hp.control.pos.le) (h.slow _ hi).1.le) fun z => ?_
  exact trace_change h hp ⟨fun _ => z,0⟩ hi

theorem advance_compare (hp : p.Regular M) (hd : 0 ≤ ρ * k) :
    ‖advance ρ k p.period - p.period.U ρ‖ ≤ 2 * factor M M ^ 2 * M * (ρ*k) := by
  have hm := hp.control.pos.le
  have ht := hp.control.time
  have hf := factor_nonneg hm p.duration
  have hu := right_mem_Icc.mpr ht
  have h := hp.control.original_compare hp.control hp.cont hp.cont
    (rfl : ρ*k = ρ*k) (show (0:ℝ) = ρ*0 by rw [mul_zero])
    hd le_rfl (le_refl 0) (fun _ _ => by simp) hu hu
  rw [← undamped_advance,advance_eq_original,advance_eq_original]
  refine h.trans ?_
  simp only [origDiff,sub_self,abs_zero,mul_zero,zero_mul,sub_zero,abs_of_nonneg hd,
    add_zero,zero_add]
  calc
    _ = 2 * factor M p.duration ^ 2 * p.duration * (ρ*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hf (factor_le hm hp.time.2) 2) (by norm_num))
        hp.time.2 ht (by positivity)) hd

private theorem scalar_diff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (a : ℝ) : ‖x - a • x‖ = |1-a| * ‖x‖ := by
  rw [show x - a • x = (1-a) • x by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs]

theorem advance_attenuation (hp : p.Regular M) (hd : 0 ≤ ρ * k) :
    ‖advance ρ k p.period - exp (-(ρ*k*p.duration)) • p.period.U ρ‖ ≤
      attenuationCost M * (ρ*k) := by
  have hm := hp.control.pos.le
  have ht := hp.control.time
  have hf := factor_nonneg hm M
  have hu : ‖p.period.U ρ‖ ≤ factor M M := by
    rw [← undamped_advance,advance_eq_original]
    exact (hp.control.original hp.cont (right_mem_Icc.mpr ht)
      (by rw [mul_zero])).trans (factor_le hm hp.time.2)
  have hc := mul_nonneg hd ht
  have he : 0 ≤ 1 - exp (-(ρ*k*p.duration)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr hc))
  have he' : 1 - exp (-(ρ*k*p.duration)) ≤ ρ*k*M :=
    le_trans (by linarith only [add_one_le_exp (-(ρ*k*p.duration))])
      (mul_le_mul_of_nonneg_left hp.time.2 hd)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.period.U ρ) _).trans ?_
  have hdif : ‖p.period.U ρ - exp (-(ρ*k*p.duration)) • p.period.U ρ‖ =
      |1-exp (-(ρ*k*p.duration))| * ‖p.period.U ρ‖ :=
    scalar_diff (p.period.U ρ) (exp (-(ρ*k*p.duration)))
  rw [hdif,abs_of_nonneg he]
  exact (add_le_add (advance_compare hp hd)
    (mul_le_mul he' hu (norm_nonneg _) (by positivity))).trans_eq
      (by unfold attenuationCost; ring)

end Kirchhoff.Unified.Forecast
