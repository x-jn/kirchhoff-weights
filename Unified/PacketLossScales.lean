module

public import Unified.PacketLossInputs
public import Unified.PacketForecastEdge

@[expose] public section

/-!
# Packet spread at the generation of a step

On the whole long edge the spread is paid in the time scale of its
source. In particular a switch into the next generation does not
change the denominator in this comparison.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label)
open Weights.Cluster (Band Param phase second central centre rigidity OnArc dissipative)
open Forecast (Orbit)
open Forecast.Packet (Scale State trace)
open Damping.Arcs (Control Damped amp)
open Damping.Waits (cutoff freq_pos one_le_freq le_freq err)
open Finset

variable {σ : Label → Param} {r : Label → ℝ} {b : Scale σ r}
    {p : Orbit Label} {s : State σ r} {A I : Finset Label}
    {H B D a R α e q ε K : ℝ} {S : ℕ → ℝ} {j : ℕ} {i : I}
    {z : ℝ → Field σ r I} {κ : Loss.Compact}

open Weights.Cluster (tolerance)
local notation "λ₀" => Damping.Waits.freq
variable {V W : ℕ → ℝ} {k M : ℕ}

theorem tiny (h : Ready a R α V S W k) (hα : α ≤ R) (hR : 2 ≤ R) (l : ℕ) :
    Weights.Cluster.radius (λ₀ R a l) ≤ tolerance (λ₀ R a l) ∧
      tolerance (λ₀ R a l) ≤ cutoff α S l ^ 2 := by
  have hu := le_freq h.rpos.le h.growth.le l
  have hg := hR.trans hu
  have hv := (h.upper l).trans (h.long_le h.small l)
  have hb := mul_le_mul (hα.trans hu) hv (zero_le_one.trans (h.Sle l))
    (freq_pos h.rpos h.apos l).le
  constructor
  · unfold Weights.Cluster.radius tolerance
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ Real.exp 1 by
      linarith only [Real.add_one_le_exp (1:ℝ)]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [hg]
  rw [tolerance,cutoff,pow_two,pow_two,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [hb]

variable {b₀ : Scale σ (fun l => λ₀ R a l.1)}

theorem spread (h : Ready a R α V S W k) (hα : α ≤ R) (hR : 2 ≤ R)
    (hb : b₀.ρ = (λ₀ R a j)⁻¹) (l : Label)
    (x : Band (σ l) (λ₀ R a l.1)) :
    |Forecast.Packet.freq b₀ x.val - Forecast.Packet.freq b₀ (σ l)| ≤ cutoff α S l.1 ^ 2 ∧
      |Forecast.Packet.drag b₀ x.val - b₀.d l| ≤ cutoff α S l.1 ^ 2 ∧
      |Forecast.Packet.drag b₀ x.val - b₀.d l| ≤ ratio a R j l * cutoff α S l.1 ^ 2 := by
  let p := phase σ (fun l => λ₀ R a l.1) b₀.ρ
  have h₀ := (freq_pos h.rpos h.apos j).le
  have hg := one_le_freq h.scale h.growth.le
  have h₁ := (tiny h hα hR l.1).1.trans (tiny h hα hR l.1).2
  have hp : ‖p l x - central p l‖ ≤ (λ₀ R a j)⁻¹ * cutoff α S l.1^2 := by
    refine (Weights.Cluster.phase_oscillation σ (fun l => λ₀ R a l.1) b₀.ρ l x).trans ?_
    rw [hb,abs_of_nonneg (inv_nonneg.mpr h₀),mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr h₀)
  have hz := mul_le_of_le_one_left (sq_nonneg (cutoff α S l.1))
    (inv_le_one_of_one_le₀ (hg j))
  have hd : |Forecast.Packet.drag b₀ x.val - b₀.d l| ≤
      (λ₀ R a j)⁻¹ * cutoff α S l.1 ^ 2 := by
    rw [Forecast.Packet.Scale.d,Forecast.Packet.drag,Forecast.Packet.drag,
      ← sub_div,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact (half_le_self (abs_nonneg _)).trans
      ((Forecast.snd_le (p l x - central p l)).trans hp)
  exact ⟨(Forecast.fst_le (p l x - central p l)).trans (hp.trans hz),hd.trans hz,
    hd.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (inv_nonneg.mpr h₀) (hg l.1)) (sq_nonneg _))⟩

end Kirchhoff.Unified.Stage.PacketLoss
