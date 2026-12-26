module

public import Unified.PacketLossDynamics
public import Unified.PacketLossRate

@[expose] public section

/-!
# Price of replacing an active packet by its center

The change of drag multiplies a bounded velocity square and retains
the inverse time unit. The velocity discrepancy is first estimated
at the same physical instant using the common stiffness.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Damping.Arcs Set

variable {H B D ρ η d k t ε z : ℝ} {c x v y w : ℝ → ℝ}
    {κ : Loss.Compact}

theorem recent_density (hb : Bounds κ H B)
    (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c x v) (hd : 0 ≤ d)
    (hz : 0 ≤ z) (hd' : |d| ≤ B*z)
    (h₀ : amp (x 0) (v 0) ≤ B * ε) (ht : t ∈ Icc 0 D) :
    |density d (v t)| ≤ 2 * κ.U^2 * (z * ε^2) := by
  refine (density_bound hd' (speed_le hc hD h hd h₀ ht)).trans ?_
  exact (show 4 * (B*z) * (speed H B * ε)^2 =
    4 * B * speed H B ^ 2 * (z * ε^2) by ring).trans_le
    (mul_le_mul_of_nonneg_right hb.recent (by positivity))

theorem active_density (hb : Bounds κ H B)
    (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c x v) (g : Damped D η k c y w)
    (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hz : 0 ≤ z) (hd' : |d| ≤ B*z)
    (h₁ : amp (x 0) (v 0) ≤ B) (h₂ : amp (y 0) (w 0) ≤ B)
    (hρ : |ρ-η| ≤ ε^2) (hδ : |d-k| ≤ ε^2) (hδ' : |d-k| ≤ z * ε^2)
    (h₀ : amp (x 0-y 0) (v 0-w 0) ≤ ε^2) (ht : t ∈ Icc 0 D) :
    |density d (v t) - density k (w t)| ≤ 2 * κ.U^2 * (z * ε^2) := by
  have hx := offset_le hc hD h g hd hk hρ hδ h₀ h₂ ht
  refine (density_tilt hd' (speed_center hc hD h hd h₁ ht)
    (speed_center hc hD g hk h₂ ht) hx hδ').trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb.active (by positivity : 0 ≤ z * ε^2))
  exact le_of_eq (by ring)

end Kirchhoff.Unified.Stage.PacketLoss
