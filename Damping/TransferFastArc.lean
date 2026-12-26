module

public import Damping.TransferShear
public import Damping.TransferJumps

@[expose] public section

/-!
# Fast reduced transfer of a physical arc

The bounds on c, c' and c'' are given on the arc itself. The correction
uses the scaled derivative. At a node the two readings are compared as
(dc/dτ)/ρ, which is independent of the time unit.
-/

noncomputable section
namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade
open Kirchhoff.Cascade.PassiveTransfer (Pair Op)
open Kirchhoff.Weights.Old (Period Area)
open Set Real

structure Arc where
  duration : ℝ
  c : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ

namespace Arc

def interval (A : Arc) := Icc 0 A.duration

def period (A : Arc) := Period.ofPhysical A.c A.duration

def speed (A : Arc) (k t : ℝ) := √(A.c t-k^2)

def energy (A : Arc) (k ρ t : ℝ) (z : Pair) :=
  corrected ρ (A.speed k t) (A.g t) z.1 (z.2 + k*z.1)

def jump (A B : Arc) (ρ σ : ℝ) :=
  |B.c 0 - A.c A.duration| + |B.g 0/σ - A.g A.duration/ρ|

def threshold (M : ℝ) := M / (2*(M⁻¹)^3)

def rate (M : ℝ) := (threshold M + 3*M^2 / (4*(M⁻¹)^5)) * M

def price (M : ℝ) := jumpCost M⁻¹ M 1 1

structure Valid (A : Arc) (M k : ℝ) : Prop where
  time : 0 ≤ A.duration
  time_le : A.duration ≤ M
  cont : Continuous A.c
  first : ∀ t ∈ A.interval, HasDerivWithinAt A.c (A.g t) A.interval t
  second : ∀ t ∈ A.interval, HasDerivWithinAt A.g (A.h t) A.interval t
  d1 : ∀ t ∈ A.interval, |A.g t| ≤ M
  d2 : ∀ t ∈ A.interval, |A.h t| ≤ M
  low : ∀ t ∈ A.interval, (M⁻¹)^2 ≤ A.c t-k^2
  high : ∀ t ∈ A.interval, A.c t-k^2 ≤ M^2

variable {A B : Arc} {M k t ρ σ : ℝ}

theorem threshold_pos (hm : 0 < M) : 0 < threshold M := by
  unfold threshold
  positivity

theorem rate_nonneg (hm : 0 < M) : 0 ≤ rate M := by
  unfold rate threshold
  positivity

theorem price_nonneg (hm : 0 < M) : 0 ≤ price M := by
  unfold price jumpCost
  positivity

theorem Valid.start (h : A.Valid M k) : 0 ∈ A.interval := left_mem_Icc.mpr h.time

theorem Valid.finish (h : A.Valid M k) : A.duration ∈ A.interval := right_mem_Icc.mpr h.time

theorem Valid.speed_pos (h : A.Valid M k) (hm : 0 < M) (ht : t ∈ A.interval) :
    0 < A.speed k t :=
  Real.sqrt_pos.mpr ((pow_pos (inv_pos.mpr hm) 2).trans_le (h.low t ht))

theorem Valid.speed_bounds (h : A.Valid M k) (hm : 0 < M) (ht : t ∈ A.interval) :
    M⁻¹ ≤ A.speed k t ∧ A.speed k t ≤ M := by
  have hp := (sq_nonneg _).trans (h.low t ht)
  exact ⟨(Real.le_sqrt (by positivity) hp).mpr (h.low t ht),
    (Real.sqrt_le_iff).mpr ⟨hm.le, h.high t ht⟩⟩

theorem Valid.fast (h : A.Valid M k) (hm : 0 < M) (hf : threshold M ≤ ρ)
    (ht : t ∈ A.interval) : |corr (A.speed k t) (A.g t)| ≤ ρ :=
  (corr_bounds (inv_pos.mpr hm) (h.speed_bounds hm ht).1
    (h.d1 t ht) (h.d2 t ht)).1.trans hf

theorem Valid.compare (h : A.Valid M k) (hm : 0 < M) (hk : |k| ≤ 1)
    (hf : threshold M ≤ ρ) (ht : t ∈ A.interval) (z : Pair) :
    M⁻¹/6*(z.1^2+z.2^2) ≤ A.energy k ρ t z ∧
      A.energy k ρ t z ≤ 9*M/2*(z.1^2+z.2^2) := by
  obtain ⟨hl, hu⟩ := h.speed_bounds hm ht
  have hp := h.speed_pos hm ht
  exact corrected_comparison hk (inv_pos.mpr hm) hl
    (by simpa only [one_div] using one_div_le_one_div_of_le hp hu) hu
    (by simpa using one_div_le_one_div_of_le (inv_pos.mpr hm) hl)
    ((threshold_pos hm).trans_le hf) (h.fast hm hf ht)

theorem Valid.energy_nonneg (h : A.Valid M k) (hm : 0 < M) (hk : |k| ≤ 1)
    (hf : threshold M ≤ ρ) (ht : t ∈ A.interval) (z : Pair) :
    0 ≤ A.energy k ρ t z :=
  le_trans (by positivity) (h.compare hm hk hf ht z).1

theorem Valid.transfer_bound (h : A.Valid M k) (hm : 0 < M) (hk : |k| ≤ 1)
    (hf : threshold M ≤ ρ) (z : Pair) :
    A.energy k ρ A.duration (reduced k A.period ρ z) ≤
      Real.exp (rate M * ρ⁻¹) * A.energy k ρ 0 z := by
  let w := fun t => reduced k (Period.ofPhysical A.c t) ρ z
  have hρ := (threshold_pos hm).trans_le hf
  have hs : ∀ t ∈ A.interval,
      ReducedAt A.interval ρ (ρ*k) A.c (fun t => (w t).1) (fun t => (w t).2) t :=
    fun t _ => reduced_solves h.cont rfl z t
  have hb := far_arc (convex_Icc _ _) h.start h.finish h.time hs rfl h.first h.second
    (inv_pos.mpr hm) h.low hρ hf h.d1 h.d2
  have h₀ : w 0 = z := by unfold w; rw [reduced_zero h.cont]; rfl
  rw [h₀, sub_zero] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (h.energy_nonneg hm hk hf h.start z))
  calc
    _ ≤ (threshold M + 3*M^2/(4*(M⁻¹)^5)) / ρ * M :=
      mul_le_mul_of_nonneg_left h.time_le (by unfold threshold; positivity)
    _ = _ := by unfold rate; rw [div_eq_mul_inv]; ring

theorem price_bound (hm : 0 < M) {c g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g) :
    jumpCost M⁻¹ M c g ≤ price M * (c+g) := by
  have h₁ := le_add_of_nonneg_right hg (a := c)
  have h₂ := le_add_of_nonneg_left hc (a := g)
  have h : jumpCost M⁻¹ M (c+g) (c+g) = price M * (c+g) := by
    unfold price jumpCost
    ring
  refine le_trans ?_ h.le
  unfold jumpCost
  gcongr

theorem Valid.node (h : A.Valid M k) (h' : B.Valid M k) (hm : 0 < M)
    (hk : |k| ≤ 1) (hf : threshold M ≤ ρ) (σ : ℝ) (z : Pair) :
    B.energy k σ 0 z ≤
      Real.exp (price M * A.jump B ρ σ) * A.energy k ρ A.duration z := by
  obtain ⟨h₁,h₂⟩ := h.speed_bounds hm h.finish
  obtain ⟨h₃,h₄⟩ := h'.speed_bounds hm h'.start
  have hj := corrected_jump (x := z.1) (y := z.2+k*z.1) (h := B.g 0) (σ := σ)
    (inv_pos.mpr hm) h₁ h₃ h₂ h₄ ((threshold_pos hm).trans_le hf) (h.fast hm hf h.finish)
  refine hj.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (h.energy_nonneg hm hk hf h.finish z))
  rw [speed, speed, Real.sq_sqrt ((sq_nonneg _).trans (h'.low 0 h'.start)),
    Real.sq_sqrt ((sq_nonneg _).trans (h.low _ h.finish)), sub_sub_sub_cancel_right]
  exact price_bound hm (abs_nonneg _) (abs_nonneg _)

end Arc

end Damping.Transfer
