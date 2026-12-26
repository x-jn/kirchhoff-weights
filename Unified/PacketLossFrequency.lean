module

public import Unified.StageLossRates
public import Unified.PacketLossInputs
public import Unified.PacketForecastFrame

@[expose] public section

/-!
# Drag bounds in the source clock

The bounds on the second coordinate hold on the entire recentered
ball. Its sign is used only at the center and almost everywhere for
the spectral probability. These are distinct requirements.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label)
open Weights.Cluster (Param Band spectralParam centre)
open Forecast.Packet (Scale drag band_snd)
open Damping.Waits (freq_pos err)
open MeasureTheory (Measure IsProbabilityMeasure)

abbrev centers (β : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) (i : Label) :=
  spectralParam β γ (ω i)
abbrev scales (a R : ℝ) (i : Label) := Damping.Waits.freq R a i.1

variable {a R α β B F L G : ℝ} {V S W : ℕ → ℝ}
    {K M : ℕ} {r : Label → ℝ} {i : Label}
    {ω : Label → ℝ} {γ : ℝ → ℝ}
    {σ : Label → Param} {b : Scale σ r}

local notation "λ₀" => Damping.Waits.freq

theorem drag_upper (h : Forecast.EdgeBox a R β F L G V S W ω γ M)
    (hb : Forecast.Packet.Frame b a R β K M ω γ)
    (hi : i ∈ Restore.support (M+1))
    (x : Band (σ i) (r i)) :
    |drag b x.val| ≤ V i.1 / λ₀ R a (M/4) := by
  have hp := band_snd h hi (hb.fibre x) (h.hi i hi)
  have hρ := (inv_pos.mpr (freq_pos h.schedule.rpos h.schedule.apos (M/4))).le
  rw [drag,hb.clock,abs_div,abs_mul,abs_of_nonneg hρ,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hρ)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by rw [div_eq_mul_inv (V _)]; ring)

theorem drag_scale (h : Forecast.EdgeBox a R β F L G V S W ω γ M)
    (hr : Ready a R α V S W K) (hB : 1 ≤ B)
    (hb : Forecast.Packet.Frame b a R β K M ω γ)
    (hi : i ∈ Restore.support (M+1)) (x : Band (σ i) (r i)) :
    |drag b x.val| ≤ B * ratio a R (M/4) i := by
  have hh := (drag_upper h hb hi x).trans (div_le_div_of_nonneg_right
    (hr.U_le_freq i.1) (freq_pos hr.rpos hr.apos (M/4)).le)
  rw [div_eq_inv_mul] at hh
  exact hh.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hh) hB)

theorem center_drag (h : Forecast.EdgeBox a R β F L G V S W ω γ M)
    (hB : a ≤ B) (hb : Forecast.Packet.Frame b a R β K M ω γ)
    (hi : i ∈ Restore.support (M+1)) :
    0 ≤ b.d i ∧ b.d i ≤ err V R a (M/4) * B := by
  have hr := h.schedule
  have hp := freq_pos hr.rpos hr.apos (M/4)
  constructor
  · rw [Forecast.Packet.Scale.d,drag,hb.clock,hb.point]
    exact div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (h.sign i hi))
      (inv_pos.mpr hp).le) zero_le_two
  have hu := ((hr.Umono (Loss.generation_le (Nat.le_of_lt_succ
    (Restore.mem_support.mp hi)))).trans (hr.step _)).trans
      (mul_le_mul_of_nonneg_right hB (zero_le_one.trans (hr.one _)))
  exact (le_abs_self _).trans ((drag_upper h hb hi (centre σ r i)).trans
    ((div_le_div_of_nonneg_right hu hp.le).trans_eq (by rw [err,div_mul_eq_mul_div,mul_comm (V _)])))

end Kirchhoff.Unified.Stage.PacketLoss
