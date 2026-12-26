module

public import Unified.PacketLossChoice

@[expose] public section

/-!
# A fixed compact bound for the new packet charges

The input H bounds the two coefficient controls and the two durations.
The input B bounds the frequency factors, the initial active amplitude,
and the ratio of each initial passive amplitude to its cutoff.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Loss (Compact)
open Damping.Arcs (factor factor_nonneg)

def speed (H B : ℝ) := factor H H * B
def offset (H B : ℝ) := factor H H * (1 + (H+2) * speed H B * H)
def budget (H B : ℝ) :=
  max (max B (factor H H)) (max (speed H B)
    (max (8 * B * speed H B * offset H B + 4 * speed H B ^ 2)
      (4 * B * speed H B ^ 2)))

structure Bounds (κ : Compact) (H B : ℝ) : Prop where
  one : 1 ≤ B
  domain : H ≤ κ.T
  large : budget H B ≤ κ.U

namespace Bounds

variable {κ : Compact} {H B : ℝ} (h : Bounds κ H B)
include h

theorem base : B ≤ κ.U :=
  (le_max_left ..).trans ((le_max_left ..).trans h.large)

theorem unit : 1 ≤ κ.U := h.one.trans h.base

theorem factor_le : factor H H ≤ κ.U :=
  (le_max_right ..).trans ((le_max_left ..).trans h.large)

theorem speed_le : speed H B ≤ κ.U :=
  (le_max_left ..).trans ((le_max_right ..).trans h.large)

theorem active : 8 * B * speed H B * offset H B + 4 * speed H B ^ 2 ≤ 2 * κ.U ^ 2 := by
  have hs : κ.U ≤ 2 * κ.U^2 := by nlinarith only [h.unit]
  exact (le_max_left ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (h.large.trans hs)))

theorem recent : 4 * B * speed H B ^ 2 ≤ 2 * κ.U^2 := by
  have hs : κ.U ≤ 2 * κ.U^2 := by nlinarith only [h.unit]
  exact (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (h.large.trans hs)))

end Bounds

theorem choose_primary (a H T m ν D P η B C₀ : ℝ)
    (hP : 0 ≤ P) (hη : 0 < η) (hη' : η ≤ 1) (hB : 1 ≤ B) :
    ∃ κ C, Loss.Primary κ a H T m ν D P η C ∧ Bounds κ D B ∧ T ≤ κ.T ∧ C₀ ≤ C := by
  obtain ⟨κ,C,h,_,hu,ht,hc⟩ :=
    Loss.choose_joint_primary a H T m ν D P η (budget D B) C₀ hP hη hη'
  exact ⟨κ,C,h,⟨hB,h.duration,hu⟩,ht,hc⟩

end Kirchhoff.Unified.Stage.PacketLoss
