module

public import Unified.PacketForecastSigned
public import Unified.ForecastTail
public import Unified.StageSmall
public import Weights.ClusterPackets

@[expose] public section

/-!
# Starting one new packet without an exit

The old central estimate and the oscillation on its entire
spectral ball are combined before paying the two-mark product.
The threshold is fixed after the waiting family and is independent
of the label and the number of edges.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Packet

open Stage Filter Cascade.Directions
open Weights.Old (length norm_asPair_symm)
open Weights.Cluster (Packets Param Band central oscillation)
open Damping.Waits (cutoff)

variable {ι : Type*} {σ : ι → Param} {r : ι → ℝ} {z : Packets σ r}
    {i : ι} {M E α a : ℝ} {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem old_size {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hc : length (central z i) ≤ 2 * E * √ε * ε^3)
    (hh : ‖oscillation z i‖ ≤ ε^4) (q : Band (σ i) (r i)) :
    length (z i q) ≤ 2 * (E+1) * √ε * ε^3 := by
  have ho : ‖z i q - central z i‖ ≤ ε^4 := ((oscillation z i).norm_coe_le_norm q).trans hh
  have hs : ε ≤ √ε := by
    apply (Real.le_sqrt hε.le hε.le).mpr
    rw [sq]
    exact mul_le_of_le_one_right hε.le hε'
  rw [← norm_asPair_symm] at hc ⊢
  have ht := norm_sub_le_norm_sub_add_norm_sub (asPair.symm (z i q)) (asPair.symm (central z i)) 0
  rw [sub_zero,sub_zero] at ht
  refine ht.trans ?_
  rw [← map_sub]
  refine (add_le_add ((asPair_symm_bound _).trans (mul_le_mul_of_nonneg_left ho
    (by norm_num : (0:ℝ) ≤ 2))) hc).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hε.le 3)]

theorem family_price (h : Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (hM : 0 ≤ M) (hE : 0 ≤ E) :
    ∀ᶠ R : ℝ in atTop, ∀ l,
      price M * (2 * (E+1)) * √(cutoff α (𝒮 R) l) ≤ 1 := by
  have hm := price_nonneg hM
  filter_upwards [h.absorb hα 0 (show (0:ℝ) < 1/2 by norm_num)
    (show 0 ≤ price M * (2*(E+1)) by positivity) zero_lt_one] with R hr
  intro l
  simpa only [pow_zero,one_mul,Real.sqrt_eq_rpow] using hr l

theorem initial_size {ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hprice : price M * (2 * (E+1)) * √ε ≤ 1)
    (hc : length (central z i) ≤ 2*E*√ε*ε^3)
    (hh : ‖oscillation z i‖ ≤ ε^4) (q : Band (σ i) (r i)) :
    price M * length (z i q) ≤ ε^3 := by
  refine (mul_le_mul_of_nonneg_left (old_size hε hε' hc hh q) (price_nonneg hM)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hprice

end Kirchhoff.Unified.Forecast.Packet
