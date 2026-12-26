module

public import Unified.PacketSampleFlux

@[expose] public section

/-!
# Offset from the true source reading over a single flight

The width of the parameter support and the uniform size of the
deviations enter through the first moment of an envelope.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Finset MeasureTheory Set
open scoped Classical
open Damping.Arcs (Control factor factor_nonneg)

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T C ρ t : ℝ} {Z : ℝ → Packets σ r} {z : Packets σ r}
  {A : Finset ι} {ε : ι → ℝ}

theorem sigmaCost_le (hH : 0 ≤ H) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hr : ∀ j, 1 ≤ r j)
    (hu : ∀ j, |(σ j).1| ≤ C*r j)
    (ha : ∀ j, ‖central z j‖ ≤ H)
    (ho : ∀ j, ‖oscillation z j‖ ≤ 2*tolerance (r j))
    (hp : ∀ j ∉ A, ‖central z j‖ ≤ 2*ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) (hε : ∀ j, ε j ≤ 1)
    (hm : ∑ j, r j * ε j ≤ 1) :
    sigmaCost A H T (phase σ r ρ) z (fun j => radius (r j) * |ρ|) ≤
      (8*C*factor H T ^ 2 + fluxPrice H T C) * ρ := by
  have hf := factor_nonneg hH T
  have hc (j : ι) : 0 ≤ ε j := (tolerance_pos _).le.trans (he j)
  have hpos (j : ι) : 0 ≤ r j := zero_le_one.trans (hr j)
  have hrate (j : ι) : |(central (phase σ r ρ) j).1| ≤ C*r j*ρ := by
    change |(σ j).1 * ρ| ≤ _
    rw [abs_mul,abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_right (hu j) hρ
  have hm' : ∑ j ∈ Aᶜ, r j * ε j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ)
      (fun j _ _ => mul_nonneg (hpos j) (hc j))).trans hm
  rw [sigmaCost,add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans (b := 8*C*factor H T ^ 2 * (∑ j ∈ Aᶜ, r j * ε j) * ρ) ?_
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hm') hρ)
    rw [mul_sum,sum_mul]
    refine sum_le_sum ?_
    intro j hj
    have hmj := (mem_compl.mp hj : j ∉ A)
    have hrj := hpos j
    have hf' := pow_le_pow_left₀ (mul_nonneg hf (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hp j hmj) hf) 2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hrate j) zero_le_two) hf' (sq_nonneg _)
      (by positivity)).trans ?_
    have hs := mul_le_of_le_one_right (hc j) (hε j)
    exact le_trans (le_of_eq (by ring : 2 * (C * r j * ρ) * (factor H T * (2*ε j))^2 =
      8*C*factor H T ^ 2 * r j * ρ * (ε j * ε j)))
      ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
  have hq := fluxPrice_nonneg hH hT hC
  refine le_trans (b := fluxPrice H T C * (∑ j, r j * ε j) * ρ) ?_
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq hm) hρ)
  rw [mul_sum,sum_mul]
  refine sum_le_sum ?_
  intro j _
  refine (fluxCost_le hH hT hC hρ h₁ (hr j) (norm_nonneg _) (ha j)
    (mul_nonneg (radius_pos _).le (abs_nonneg _)) (abs_nonneg _) (norm_nonneg _)
    (tolerance_le_one _) (tolerance_pos _).le ?_ (ho j) (hrate j)).trans ?_
  · rw [abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_right (radius_small _) hρ
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (he j) (hpos j)) hq) hρ

theorem OnArc.offset_drift (h : OnArc ν β (phase σ r ρ) Z (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : dissipative ν (phase σ r ρ))
    (hσ : ∀ j, 0 ≤ (σ j).2 * ρ)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hr : ∀ j, 1 ≤ r j)
    (hu : ∀ j, |(σ j).1| ≤ C*r j)
    (ha : ∀ j, ‖central (Z 0) j‖ ≤ H)
    (ho : ∀ j, ‖oscillation (Z 0) j‖ ≤ 2*tolerance (r j))
    (hp : ∀ j ∉ A, ‖central (Z 0) j‖ ≤ 2*ε j)
    (he : ∀ j, tolerance (r j) ≤ ε j) (hε : ∀ j, ε j ≤ 1)
    (hm : ∑ j, r j * ε j ≤ 1) (ht : t ∈ Icc 0 T) :
    |(reading ν A β (Z t)).1 - (reading ν A β (Z 0)).1| ≤ driftPrice H T C * ρ := by
  have hT := ht.1.trans ht.2
  have hv := (h.drift hc hd hσ
    (fun j => Filter.Eventually.of_forall (phase_oscillation σ r ρ j)) ht
    (left_mem_Icc.mpr hT) A).1
  rw [sub_zero,abs_of_nonneg ht.1] at hv
  have hq := fluxPrice_nonneg hc.pos.le hT hC
  exact hv.trans ((mul_le_mul
    (sigmaCost_le hc.pos.le hT hC hρ h₁ hr hu ha ho hp he hε hm)
    ht.2 ht.1 (by positivity)).trans_eq (by unfold driftPrice; ring))

end Kirchhoff.Weights.Cluster
