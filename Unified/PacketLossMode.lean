module

public import Unified.PacketLossAggregate
public import Unified.PacketLossRate

@[expose] public section

/-!
# The three label classes in a packet loss comparison

All model velocities on active labels are central, with zero padding
for a missing mode. Retained labels compare at the same spectral point.
Recent passive labels have zero model charge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Weights.Cluster (Pair)
open MeasureTheory (Measure IsProbabilityMeasure)
open Loss (Compact variation)
open Set

variable {κ : Compact} {q e D E ε τ : ℝ}

theorem density_small (hq : 0 ≤ q) (hε : 0 ≤ ε) (h₁ : ε ≤ 1)
    {d v : ℝ} (hd : |d| ≤ q * κ.U) (hv : |v| ≤ κ.U * ε) :
    |density d v| ≤ 4 * q * κ.U^3 * ε := by
  have h := κ.hU
  refine (density_bound hd hv).trans ?_
  rw [show 4 * (q * κ.U) * (κ.U * ε)^2 = 4 * q * κ.U^3 * ε * ε by ring]
  exact mul_le_of_le_one_right (by positivity) h₁

theorem density_close {d v w : ℝ} (hd : |d| ≤ q * κ.U)
    (hv : |v| ≤ κ.U * ε) (hw : |w| ≤ κ.U * ε)
    (he : abs (|v| - |w|) ≤ 2 * (variation κ.U κ.T * e)) :
    |density d v - density d w| ≤ 16 * q * κ.U^2 * (variation κ.U κ.T * e) * ε :=
  (density_diff hd hv hw he).trans_eq (by ring)

theorem active {f v w : ℝ → ℝ} {d : ℝ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (hd : |d| ≤ q*κ.U)
    (hv : ∀ t ∈ Icc 0 D, |v t| ≤ κ.U)
    (hw : ∀ t ∈ Icc 0 E, |w t| ≤ κ.U)
    (hgap : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 E → abs (|v t| - |w t|) ≤ e)
    (hc : ∀ t ∈ Icc 0 D, |f t - density d (v t)| ≤ τ) :
    RateBounds κ q e D E 1 τ f (fun t => density d (w t)) := by
  have hle := Loss.variation_one κ.hU κ.hT
  have hy : e ≤ 2 * (variation κ.U κ.T * e) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left he (by linarith)
  constructor
  · intro t ht
    rw [add_comm]
    exact (show |f t| ≤ |f t - density d (v t)| + |density d (v t)| by
      simpa using abs_sub_le (f t) (density d (v t)) 0).trans (add_le_add (hc t ht)
      (density_small hq zero_le_one le_rfl hd (by simpa using hv t ht)))
  · intro t ht
    exact density_small hq zero_le_one le_rfl hd (by simpa using hw t ht)
  intro t ht ht'
  rw [add_comm]
  exact (abs_sub_le _ (density d (v t)) _).trans (add_le_add (hc t ht)
    (density_close hd (by simpa using hv t ht) (by simpa using hw t ht')
      ((hgap t ht ht').trans hy)))

theorem recent {f : ℝ → ℝ} (hf : ∀ t ∈ Icc 0 D, |f t| ≤ τ) :
    RateBounds κ q e D E 0 τ f 0 := by
  constructor
  · simpa using hf
  · simp
  intro t ht _
  simpa using hf t ht

theorem retained {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p : C(Ω,Pair)) (v w : ℝ → C(Ω,ℝ))
    (hq : 0 ≤ q) (hε : 0 ≤ ε) (h₁ : ε ≤ 1)
    (hd : ∀ᵐ x ∂ν, |(p x).2/2| ≤ q*κ.U)
    (hv : ∀ t ∈ Icc 0 D, ∀ᵐ x ∂ν, |v t x| ≤ κ.U * ε)
    (hw : ∀ t ∈ Icc 0 E, ∀ᵐ x ∂ν, |w t x| ≤ κ.U * ε)
    (hc : ∀ t, t ∈ Icc 0 D → t ∈ Icc 0 E → ∀ᵐ x ∂ν,
      |v t x - w t x| ≤ 2 * (variation κ.U κ.T * e)) :
    RateBounds κ q e D E ε 0 (fun t => rate ν p (v t)) (fun t => rate ν p (w t)) := by
  constructor
  · intro t ht
    rw [add_zero]
    apply rate_bound
    filter_upwards [hd,hv t ht] with x h₁' h₂
    exact density_small hq hε h₁ h₁' h₂
  · intro t ht
    apply rate_bound
    filter_upwards [hd,hw t ht] with x h₁' h₂
    exact density_small hq hε h₁ h₁' h₂
  intro t ht ht'
  rw [add_zero]
  apply rate_diff
  filter_upwards [hd,hv t ht,hw t ht',hc t ht ht'] with x h₁' h₂ h₃ h₄
  exact density_close h₁' h₂ h₃ ((Loss.magnitudes ..).trans h₄)

end Kirchhoff.Unified.Stage.PacketLoss
