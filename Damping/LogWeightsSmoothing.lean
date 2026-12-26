module

public import Damping.LocalDefs
public import Damping.PowersAbsorb
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral smoothing after modal decay

For a spectral frequency `ω` of the square root of the operator,
multiplication by `ω^(2*q)` represents the power `A^q`.
The pointwise decay hypothesis below is the conclusion of the additional
decay part of Theorem 2.1. No discrete spectrum assumption enters.
-/

noncomputable section

open Set Real MeasureTheory

namespace Damping.LogWeights

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Y]
  {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ} {J : Set ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {δ σ C κ t : ℝ}

/-- Arbitrary powers are absorbed by any strictly positive decay rate.
The input `e` can be the integrable initial graph density. -/
theorem memLp_power_of_exp_bound {e : Y → ℝ} {f : Y → E}
    (hm : Measurable ω) (hω : ∀ᵐ y ∂ν, 1 ≤ ω y)
    (hδ : 0 < δ) (hσ : 0 < σ) (hκ : 0 < κ) (ht : 0 < t)
    (he : Integrable e ν) (hf : AEStronglyMeasurable f ν)
    (hd : ∀ᵐ y ∂ν, ‖f y‖ ^ 2 ≤
      C * exp (-κ * (δ * (ω y) ^ (2 * σ)) * t) * e y)
    (q : ℝ) :
    MemLp (fun y => (ω y ^ (2 * q)) • f y) 2 ν := by
  have hs : AEStronglyMeasurable (fun y => (ω y ^ (2 * q)) • f y) ν :=
    (hm.pow_const (2 * q)).aestronglyMeasurable.smul hf
  obtain ⟨B,hB,hpow⟩ := Powers.absorb_rpow (le_max_right (4 * q) 0)
    (show 0 < 2 * σ by positivity) (show 0 < κ * δ * t by positivity)
  rw [memLp_two_iff_integrable_sq_norm hs]
  refine Integrable.mono_nonneg (he.const_mul (B * C))
    (hs.norm.pow 2)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ?_
  filter_upwards [hω, hd] with y hy hdy
  have hw := zero_lt_one.trans_le hy
  change ‖(ω y ^ (2 * q)) • f y‖ ^ 2 ≤ B * C * e y
  have hmul := (rpow_le_rpow_of_exponent_le hy (le_max_left (4 * q) 0)).trans (hpow _ hw.le)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _), mul_pow,
    sq (ω y ^ (2 * q)), ← rpow_add hw, show 2 * q + 2 * q = 4 * q by ring]
  refine (mul_le_mul hmul hdy (sq_nonneg _) (by positivity)).trans ?_
  have hc : exp (κ * δ * t * ω y ^ (2 * σ)) *
      exp (-κ * (δ * ω y ^ (2 * σ)) * t) = 1 := by
    rw [← Real.exp_add, show κ * δ * t * ω y ^ (2 * σ) +
      -κ * (δ * ω y ^ (2 * σ)) * t = 0 by ring, exp_zero]
  calc
    _ = B * C * e y * (exp (κ * δ * t * ω y ^ (2 * σ)) *
      exp (-κ * (δ * ω y ^ (2 * σ)) * t)) := by ring
    _ ≤ _ := by rw [hc, mul_one]

/-- The smoothing step of Corollary 2.3. At each positive time both
components belong to every power domain, including negative powers because
the frequency is at least one. The proof also works for any positive power
damping for which the same pointwise decay bound has been established. -/
theorem smoothing_of_decay
    (hs : Local.IsSolution ν ω g m J 0 u₀ v₀ u v)
    (hm : Measurable ω) (hω : ∀ᵐ y ∂ν, 1 ≤ ω y)
    (hδ : 0 < δ) (hσ : 0 < σ) (hg : ∀ᵐ y ∂ν, g y = δ * (ω y) ^ (2 * σ))
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hd : ∀ᵐ y ∂ν, ∀ s ∈ J,
      ‖ω y • u s y‖ ^ 2 + ‖v s y‖ ^ 2 ≤
        C * Real.exp (-κ * g y * s) * (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2))
    (htJ : t ∈ J) (ht : 0 < t) (q : ℝ) :
    MemLp (fun y => (ω y ^ (2 * q)) • u t y) 2 ν ∧
    MemLp (fun y => (ω y ^ (2 * q)) • v t y) 2 ν := by
  let e := fun y => Local.density (ω y) (u 0 y) (v 0 y)
  have he : Integrable e ν := (hs.domain 0 hs.start).weighted
  have hd' : ∀ᵐ y ∂ν, ‖u t y‖ ^ 2 + ‖v t y‖ ^ 2 ≤
      C * exp (-κ * (δ * (ω y) ^ (2 * σ)) * t) * e y := by
    filter_upwards [hω, hg, hd, hs.modes] with y hy hgy hdy hy0
    have hw := zero_lt_one.trans_le hy
    have hnorm : ‖u t y‖ ≤ ‖ω y • u t y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hw.le]
      exact le_mul_of_one_le_left (norm_nonneg _) hy
    rw [← hgy]
    refine le_trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) _)
      ((hdy t htJ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have hu₀ : u 0 y = u₀ y := hy0.initialU
    have hv₀ : v 0 y = v₀ y := hy0.initialV
    dsimp [e, Local.density]
    rw [hu₀, hv₀]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hw.le)
  constructor
  · refine memLp_power_of_exp_bound (C := C) hm hω hδ hσ hκ ht he (hs.domain t htJ).measU ?_ q
    exact hd'.mono fun _ hyt => (le_add_of_nonneg_right (sq_nonneg _)).trans hyt
  · refine memLp_power_of_exp_bound (C := C) hm hω hδ hσ hκ ht he (hs.domain t htJ).measV ?_ q
    exact hd'.mono fun _ hyt => (le_add_of_nonneg_left (sq_nonneg _)).trans hyt

end Damping.LogWeights
