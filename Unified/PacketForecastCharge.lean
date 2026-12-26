module

public import Unified.PacketForecastData

@[expose] public section

/-!
# Integrating the full model loss

Passive damping can have either sign outside the support of the
law. Only the estimate of the sign uses positivity on that support.
Both periodic active velocities, including the low one, enter the
active summand.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Weights.Cluster (Param Band Pair Packets)
open Finset MeasureTheory

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ}
    {b : Scale σ r} {s t : State σ r} {i : ι} {p : Orbit ι}
    {P Q : Parameter → Orbit ι} {K : Set Parameter}
    {ε F : ι → ℝ} {A B C δ M L : ℝ}


open Damping.Arcs

theorem charge_nonneg (h : Dissipative b) (hp : p.Regular M)
    (ha : ∀ i ∈ p.active, 0 ≤ b.d i) (s : State σ r) : 0 ≤ charge b p s := by
  refine intervalIntegral.integral_nonneg hp.control.time ?_
  intro t _
  refine add_nonneg (rate_nonneg ha p.v t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ?_)
  refine sum_nonneg fun i hi => integral_nonneg_of_ae ?_
  exact (h i hi).mono fun q hq => mul_nonneg hq (sq_nonneg _)

theorem passive_bound (h : Data b M δ ε F) {u : ℝ}
    (hv : ∀ i ∈ b.old, ∀ q, |passiveV b p s i u q| ≤ factor M M * ε i ^ 2) :
    |passiveRate b p s u| ≤ 4 * (δ * factor M M ^ 2) := by
  rw [passiveRate,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  have hr := h.radius
  refine le_trans ?_ (mul_le_of_le_one_right
    (show 0 ≤ δ * factor M M ^ 2 by positivity) h.mass)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hh (q : Band (σ i) (r i)) :
      ‖drag b q.val * (passiveV b p s i u q)^2‖ ≤ δ * factor M M ^ 2 * ε i ^ 4 := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    refine (mul_le_mul (h.oldDrag i hi q)
      (pow_le_pow_left₀ (abs_nonneg _) (hv i hi q) 2) (sq_nonneg _) hr).trans_eq ?_
    ring
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := b.ν i)
    (f := fun q => drag b q.val * (passiveV b p s i u q)^2) (Filter.Eventually.of_forall hh)

theorem charge_bound (h : Data b M δ ε F) (hp : p.Regular M)
    (ha : ∀ i ∈ p.active, 0 ≤ b.d i ∧ b.d i ≤ δ)
    (hv : ∀ u ∈ Set.Icc 0 p.duration, ∀ i ∈ b.old,
      ∀ q, |passiveV b p s i u q| ≤ factor M M * ε i ^ 2) :
    |charge b p s| ≤ lossCap M * δ := by
  let C := 4*(δ*M) + 4*(δ * factor M M ^ 2)
  have hm := hp.control.pos.le
  have hr := h.radius
  have ht := hp.control.time
  have hC : 0 ≤ C := by unfold C; positivity
  have hle (u : ℝ) (hu : u ∈ Set.uIoc 0 p.duration) :
      ‖rate p.active b.d p.v u + passiveRate b p s u‖ ≤ C := by
    rw [Set.uIoc_of_le ht] at hu
    have hu' := Set.Ioc_subset_Icc_self hu
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (passive_bound h (hv u hu')))
    rw [abs_of_nonneg (rate_nonneg (fun i hi => (ha i hi).1) p.v u)]
    exact rate_ceiling hr (fun i hi => (ha i hi).2) (hp.kinetic u hu')
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hp.time.2 hC).trans_eq
    (by unfold C lossCap; ring))

end Kirchhoff.Unified.Forecast.Packet
