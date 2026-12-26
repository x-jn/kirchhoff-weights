module

public import Unified.PacketLossBudget
public import Unified.StagePhysicalError

@[expose] public section

/-!
# The two velocity discrepancies on the appended edge

Active packets are compared to their own centers at the same times.
On retained packets both evolutions use the same physical frequency
and drag. Only their initial values and stiffness histories differ.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Damping.Arcs Set

variable {H B D E ρ η d k t ε e : ℝ} {c b x v y w : ℝ → ℝ}
    {κ : Loss.Compact}

theorem speed_le (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c x v) (hd : 0 ≤ d)
    (hz : amp (x 0) (v 0) ≤ B * ε) (ht : t ∈ Icc 0 D) :
    |v t| ≤ speed H B * ε := by
  have hF := factor_nonneg hc.pos.le H
  rw [speed,mul_assoc]
  exact (le_amp_snd ..).trans ((hc.damped hd h ht).trans
    (mul_le_mul (Passive.factor_stop hc.pos.le hD) hz (amp_nonneg ..) hF))

theorem speed_center (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c x v) (hd : 0 ≤ d)
    (hz : amp (x 0) (v 0) ≤ B) (ht : t ∈ Icc 0 D) :
    |v t| ≤ speed H B := by
  simpa using speed_le (B := B) (ε := 1) hc hD h hd (by simpa using hz) ht

theorem offset_le (hc : Control H D c) (hD : D ≤ H)
    (h : Damped D ρ d c x v) (g : Damped D η k c y w)
    (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hρ : |ρ-η| ≤ ε) (hd' : |d-k| ≤ ε)
    (hz : amp (x 0-y 0) (v 0-w 0) ≤ ε) (hy : amp (y 0) (w 0) ≤ B)
    (ht : t ∈ Icc 0 D) :
    |v t-w t| ≤ offset H B * ε := by
  have h₀ := (abs_nonneg _).trans hρ
  have h₁ := (amp_nonneg ..).trans hy
  have h₂ := hc.time
  have h₃ := hc.pos
  have hf := factor_nonneg hc.pos.le D
  have hF := Passive.factor_stop hc.pos.le hD
  have hF₀ := hf.trans hF
  have hh := hc.compare hc hd hk h g (le_refl (0:ℝ)) (by simp) ht
  rw [mul_zero,zero_add] at hh
  refine (le_amp_snd ..).trans (hh.trans ?_)
  refine le_trans (b := factor H H * (ε + (ε*H+2*ε) * (factor H H * B) * H)) ?_ ?_
  · have h₄ := amp_nonneg (y 0) (w 0)
    have h₅ := amp_nonneg (x 0-y 0) (v 0-w 0)
    gcongr
  unfold offset speed
  exact le_of_eq (by ring)

theorem retained_le (hk : Bounds κ H B)
    (hc : Control H D c) (hb : Control H E b) (hD : D ≤ H)
    (h : Damped D ρ d c x v) (g : Damped E ρ d b y w) (hd : 0 ≤ d)
    (hz : amp (x 0-y 0) (v 0-w 0) ≤ 2*e)
    (hρ : |ρ| ≤ 1) (hy : amp (y 0) (w 0) ≤ 1)
    (he : ∀ u, u ∈ Icc 0 D → u ∈ Icc 0 E → |c u-b u| ≤ e)
    (ht : t ∈ Icc 0 D) (ht' : t ∈ Icc 0 E) :
    |v t-w t| ≤ 2 * (Loss.variation κ.U κ.T * e) := by
  have h₀ := (abs_nonneg _).trans (he _ ht ht')
  have hx := (mul_le_of_le_one_left (amp_nonneg (y 0) (w 0)) hρ).trans hy
  rw [mul_left_comm (2:ℝ)]
  exact Loss.overlap hc hb h g hd hz hx (fun u hu hu' => (he u hu hu').trans (by linarith))
    ht ht' (ht.2.trans (hD.trans hk.domain))
    ((Passive.factor_stop hc.pos.le (ht.2.trans hD)).trans hk.factor_le)

end Kirchhoff.Unified.Stage.PacketLoss
