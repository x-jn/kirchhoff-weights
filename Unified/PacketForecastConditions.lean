module

public import Unified.PacketForecastSize
public import Unified.ForecastBudget
public import Damping.TransferFuture

@[expose] public section

/-!
# One scale choice after the waiting family

All packet estimates are uniform over the finite sets of retained
labels, every frequency in their balls and all admissible cuts.
The constants D, Z, J and G control the two marked orbits, the
central removal amplitudes, the Lipschitz estimates and the
preceding cost respectively.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Cascade (Label activeAt)
open Stage MeasureTheory Finset
open Weights.Cluster (Param Band spectralParam)
open Damping.Waits (freq_pos freq_mono freq_add err cutoff old_ratio_small)
open Damping.Transfer (slowThreshold slowThreshold_pos slow_of_threshold)

local notation "λ₀" => Damping.Waits.freq

variable {a R β B L C D α : ℝ} {U S H : ℕ → ℝ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {K M : ℕ} {i : Label}
    {r : Label → ℝ} {σ : Label → Param}


open Filter

structure Conditions (a R α β B L D Z J G η : ℝ) (W : ℕ) (U S H : ℕ → ℝ) : Prop where
  time : Schedule a R U S H
  large : Real.exp 1 ≤ D
  alpha : 0 < α
  lower : 4*L ≤ R
  upper : 2 ≤ (a^2-1)*R
  tilt : (2*L * total a R U H)^2 ≤ (2*D)⁻¹
  energy : G * (count W * total a R U H) ≤ η/3
  variation : budget β D W a R U H ≤ η/3
  short : budget β D W a R U H ≤ 1
  product : J * budget β D W a R U H ≤ 1
  price : ∀ l, Packet.price D * (2 * (Z+1)) * √(cutoff α S l) ≤ 1
  opening : ∀ l, (2 * (Z+1)) * √(cutoff α S l) ≤ 1
  mass : ∀ I : Finset Label, ∑ i ∈ I, moment a R α S 0 4 i.1 ≤ 1
  drift : ∀ I : Finset Label, B*a^2 * ∑ i ∈ I, moment a R α S 1 4 i.1 ≤ 1
  start : ∀ I : Finset Label, (3 + |β|) * ∑ i ∈ I, moment a R α S 0 4 i.1 ≤ η/3

theorem uniform {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {Z η : ℝ}
    (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hD : Real.exp 1 ≤ D)
    (hB : 0 ≤ B) (hZ : 0 ≤ Z) (hη : 0 < η)
    (β L J G : ℝ) (W : ℕ) :
    ∀ᶠ R : ℝ in atTop, Conditions a R α β B L D Z J G η W (𝒰 R) (𝒮 R) (ℋ R) := by
  have hd := (Real.exp_pos _).trans_le hD
  have h₀ := (h.total_tendsto.const_mul (count W)).const_mul G
  rw [mul_zero,mul_zero] at h₀
  have ht : 0 < η/3 := by positivity
  have hfour : (0:ℝ) < 4 := by norm_num
  have ha : 0 < a^2-1 := sub_pos.mpr (one_lt_pow₀ h.growth (by decide))
  filter_upwards [h.schedules,eventually_ge_atTop (4*L),eventually_ge_atTop (2/(a^2-1)),
    Damping.Transfer.large_scale h hα hd (1/2) (2*L) W,
    h₀.eventually_le_const ht,budget_small h β D J W (lt_min ht zero_lt_one),
    family_price h hα hd.le hZ,
    h.absorb hα 0 (show (0:ℝ)<1/2 by norm_num) (show 0 ≤ 2*(Z+1) by positivity) zero_lt_one,
    family_sum h hα 0 hfour (show (0:ℝ) ≤ 1 by norm_num) zero_lt_one,
    family_sum h hα 1 hfour (show 0 ≤ B*a^2 by positivity) zero_lt_one,
    family_sum h hα 0 hfour (show 0 ≤ 3 + |β| by positivity) ht]
    with R hw hr hu hk he hv hp hz hm h₁ h₂
  refine ⟨hw,hD,hα,hr,(div_le_iff₀' ha).mp hu,hk.2.2,he,
    (le_min_iff.mp hv.1).1,(le_min_iff.mp hv.1).2,hv.2,hp,?_,?_,h₁,h₂⟩
  · simpa only [pow_zero,one_mul,Real.sqrt_eq_rpow] using hz
  · simpa only [one_mul] using hm

end Kirchhoff.Unified.Forecast.Packet
