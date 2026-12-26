module

public import Unified.ForecastOmitted
public import Unified.ForecastPhysical
public import Unified.ForecastMotion
public import Unified.StageSmall
public import Damping.TransferWindow
public import Damping.TransferFuture

@[expose] public section

/-!
# The actual scale of one appended edge

Use the same modal frequency box as for the stopped arcs. Old labels
use the generation of the edge throughout. In particular their
damping does not get rescaled a second time on the first target step.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade Stage Finset Damping.Waits
open Damping.Transfer (slowThreshold slowThreshold_pos slow_of_threshold shear_ratio_small)

variable {a R β B F C D L α : ℝ} {U S H : ℕ → ℝ} {K M m : ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {i : Label}

abbrev EdgeBox (a R β B F C : ℝ) (U S H : ℕ → ℝ)
    (ω : Label → ℝ) (γ : ℝ → ℝ) (M : ℕ) :=
  Damping.Transfer.Modal.Box a R β B F C U S H Prod.fst ω γ
    (Restore.support (M+1)) (activeAt M) (M/4)

def edge (a R β : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) (K M : ℕ) :=
  physical β (Damping.Waits.freq R a (M/4)) (oldLabels K M) ω γ

theorem old_mem (hi : i ∈ oldLabels K M) : i ∈ Restore.support (M+1) :=
  Restore.mem_support.mpr ((Restore.mem_support.mp
    (mem_sdiff.mp (old_passive K M hi)).1).trans (Nat.lt_succ_self M))

theorem edge_d (h : EdgeBox a R β B F C U S H ω γ M) (hi : i ∈ Restore.support (M+1))
    (K : ℕ) : (edge a R β ω γ K M).d i = Real.sqrt β * γ (ω i) / Damping.Waits.freq R a (M/4) :=
  physical_d _ _ _ (h.pos i hi)

theorem edge_drag (h : EdgeBox a R β B F C U S H ω γ M) (hi : i ∈ Restore.support (M+1))
    (hnear : ω i ≤ B * Damping.Waits.freq R a (M/4)) (K : ℕ) :
    0 ≤ (edge a R β ω γ K M).d i ∧ (edge a R β ω γ K M).d i ≤ err U R a (M/4) := by
  have hf := (freq_pos h.schedule.rpos h.schedule.apos (M/4)).le
  rw [edge_d h hi]
  exact ⟨div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h.sign i hi)) hf,
    div_le_div_of_nonneg_right (scaled_damping_le h.upper (h.sign i hi)
      (h.drag _ hi _ hnear)) hf⟩

theorem old_motion (h : EdgeBox a R β B F C U S H ω γ M) (K : ℕ)
    {η : ℝ} (hη : 0 ≤ η)
    (hm : B * ∑ i ∈ oldLabels K M, moment a R α S 1 4 i.1 ≤ η) :
    ∑ i ∈ oldLabels K M, (edge a R β ω γ K M).ρ i * sizes α S i ^ 4 ≤
      η * err U R a (M/4) := by
  have hw := h.schedule
  have hf := freq_pos hw.rpos hw.apos (M/4)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (clock_le_err hw.rpos hw.growth hw.one (M/4)) hη)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (inv_pos.mpr hf).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [moment,pow_one, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← mul_assoc, mul_right_comm (B * _), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.hi i (old_mem hi)) hf.le)
    (pow_nonneg (cutoff_pos ..).le _)

theorem edge_data (h : EdgeBox a R β B F C U S H ω γ M)
    (hD : Real.exp 1 ≤ D) (hK : B * a⁻¹ ^ K ≤ slowThreshold D)
    (hsmall : (F * total a R U H) ^ 2 ≤ (2*D)⁻¹)
    (hα : 0 < α)
    (hm : ∑ i ∈ oldLabels K M, moment a R α S 0 4 i.1 ≤ 1)
    (hv : B * ∑ i ∈ oldLabels K M, moment a R α S 1 4 i.1 ≤ 1) :
    Data (edge a R β ω γ K M) D (err U R a (M/4)) (sizes α S) := by
  have hw := h.schedule
  have hd := (Real.exp_pos _).trans_le hD
  have hb := zero_le_one.trans h.box
  refine ⟨hD,(hw.errpos _).le,?_,?_,?_,?_,fun _ _ => cutoff_le_one hw hα _,?_,?_⟩
  · intro i hi
    have ho := old_mem (K := K) (M := M) hi
    exact slow_of_threshold hd (h.rel ho)
      (old_ratio_small (j := M/4) (l := i.1) hw.rpos hw.growth (slowThreshold_pos hd) hK
        (by have := mem_old.mp (show i ∈ oldLabels K M from hi); omega) (h.hi i ho))
  · intro i hi
    have ho := old_mem (K := K) (M := M) hi
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h.sign i ho)) (h.pos i ho).le
  · intro i hi
    have ho := old_mem (K := K) (M := M) hi
    exact shear_ratio_small hw h.upper (zero_le_one.trans h.dual) (h.pos i ho)
      (h.lo i ho) (h.sign i ho) (h.drag i ho _ (h.hi i ho)) hsmall
  · intro i hi
    have ho := old_mem (K := K) (M := M) hi
    have he := mem_old.mp (show i ∈ oldLabels K M from hi)
    exact (edge_drag h ho ((h.hi i ho).trans
      (mul_le_mul_of_nonneg_left (freq_mono hw.rpos.le hw.growth.le (by omega)) hb)) K).2
  · simp only [moment,pow_zero,one_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at hm
    exact hm
  · exact (old_motion h K zero_le_one hv).trans_eq (one_mul _)

end Kirchhoff.Unified.Forecast
