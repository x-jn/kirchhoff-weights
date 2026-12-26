module

public import Weights.ClusterDriftBound
public import Weights.ClusterOffsetBudget

@[expose] public section

/-!
# Drift of the corrected packet stiffness

Corrections are not assumed to be smaller than the present time unit.
The derivative of each correction is estimated instead. One frequency
moment of the cutoff pays for the sum over the entire support.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Finset MeasureTheory
open scoped Classical
open Damping.Arcs (factor factor_nonneg)

variable {H T C ρ a τ r u κ b : ℝ}

def fluxPrice (H T C : ℝ) :=
  4 * (peak H T H 2)^2 + 2*C * markError H T 2 H 2

theorem fluxPrice_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    0 ≤ fluxPrice H T C := by
  have := markError_nonneg hH hT hH
  unfold fluxPrice
  positivity

theorem fluxCost_le (hH : 0 ≤ H) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hK : a ≤ H) (hb : 0 ≤ b) (_hu : 0 ≤ u) (hk : 0 ≤ κ)
    (hl : τ ≤ 1) (hτ : 0 ≤ τ) (h₀ : b ≤ 2*τ*ρ)
    (h₂ : κ ≤ 2*τ) (h₃ : u ≤ C*r*ρ) :
    fluxCost H T b u a κ ≤ fluxPrice H T C * (r*τ) * ρ := by
  have hf := factor_nonneg hH T
  have hin := h₀.trans (mul_le_of_le_one_right (by positivity) h₁)
  have he := markError_le hH hT ha hK hb hk hl hτ hin h₂
  have hp : peak H T a κ ≤ peak H T H 2 :=
    mul_le_mul_of_nonneg_left (add_le_add hK (by linarith only [h₂,hl])) hf
  have ha' : 0 ≤ markError H T b a κ := by unfold markError peak spreadCost; positivity
  have he' := mul_le_mul (mul_le_mul_of_nonneg_left h₃ zero_le_two) he ha' (by positivity)
  have hh : b ≤ 2 * (r*τ) * ρ :=
    h₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hτ hr) zero_le_two) hρ)
  have hb' := mul_le_mul (mul_le_mul_of_nonneg_left hh zero_le_two)
    (pow_le_pow_left₀ (show 0 ≤ peak H T a κ by unfold peak; positivity) hp 2)
    (sq_nonneg _) (by positivity)
  unfold fluxCost fluxPrice
  unfold markError at he' ⊢
  linarith only [hb',he']

def driftPrice (H T C : ℝ) :=
  (8*C*factor H T ^ 2 + fluxPrice H T C) * T

theorem driftPrice_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    0 ≤ driftPrice H T C := by
  have := fluxPrice_nonneg hH hT hC
  unfold driftPrice
  positivity

end Kirchhoff.Weights.Cluster
