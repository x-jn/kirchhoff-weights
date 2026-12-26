module

public import Unified.PacketLossInputs
public import Weights.ClusterForecastInitial

@[expose] public section

/-!
# From the packet box to the retained initial discrepancy

The two centers are read independently at a change of labels. Only
the retained labels require comparison with an earlier packet.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label)
open Weights.Cluster (Band Param phase second central centre rigidity OnArc dissipative)
open Forecast (Orbit)
open Forecast.Packet (Scale State trace)
open Damping.Arcs (Control Damped amp)
open Damping.Waits (cutoff freq)
open Finset

variable {σ : Label → Param} {r : Label → ℝ} {b : Scale σ r}
    {p : Orbit Label} {s : State σ r} {A I : Finset Label}
    {H B D a R α e q ε K : ℝ} {S : ℕ → ℝ} {j : ℕ} {i : I}
    {z : ℝ → Field σ r I} {κ : Loss.Compact}

open Weights.Cluster (assemble assemble_apply Pair oscillation)
open Forecast.Packet (newMass retainedError)
variable {x : I → Pair} {h : Field σ r I} {w : ℝ}

theorem deviation_le (hr : ∀ j, 1 ≤ r j)
    (hm : newMass b I s h ≤ w) (i : I) :
    ‖h i - retainedError b s i.val‖ ≤ w := by
  refine (le_mul_of_one_le_left (norm_nonneg _) (hr i.val)).trans ?_
  exact (single_le_sum (f := fun j : I => r j.val * ‖h j - retainedError b s j.val‖)
    (fun j _ => mul_nonneg (zero_le_one.trans (hr _)) (norm_nonneg _))
    (mem_univ i)).trans hm

theorem retained_gap (hz : z 0 = assemble x h)
    (hi : i.val ∈ b.old)
    (hr : ∀ j, 1 ≤ r j) (hm : newMass b I s h ≤ w)
    (hx : ‖x i - central s.z i.val‖ ≤ √ε * w) (hε : ε ≤ 1)
    (hw : 0 ≤ w) (he : w ≤ e) (u : Band (σ i.val) (r i.val)) :
    ‖z 0 i u - s.z i.val u‖ ≤ 2*e := by
  have hs : √ε ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one,by simpa using hε⟩
  have hx' := hx.trans ((mul_le_of_le_one_left hw hs).trans he)
  have hp := (((h i - retainedError b s i.val).norm_coe_le_norm u).trans
    (deviation_le hr hm i)).trans he
  have hd : z 0 i u - s.z i.val u =
      x i - central s.z i.val + (h i - retainedError b s i.val) u := by
    rw [hz,assemble_apply,retainedError,ite_eq_left hi]
    change x i + h i u - s.z i.val u =
      x i - central s.z i.val + (h i u - (s.z i.val u - central s.z i.val))
    abel
  rw [hd,two_mul]
  exact (norm_add_le ..).trans (add_le_add hx' hp)

theorem passive_size (hz : z 0 = assemble x h)
    (hx : ‖x i‖ ≤ ε) (hh : ‖h i‖ ≤ ε^2) (hε : 0 ≤ ε) (h₁ : ε ≤ 1)
    (hB : 2 ≤ B) (u : Band (σ i.val) (r i.val)) :
    ‖z 0 i u‖ ≤ B * ε := by
  rw [hz,assemble_apply]
  have hs := ((h i).norm_coe_le_norm u).trans (hh.trans (show ε^2 ≤ ε by rw [sq]; exact mul_le_of_le_one_right hε h₁))
  exact ((norm_add_le ..).trans (add_le_add hx hs)).trans
    ((two_mul ε).symm.trans_le (mul_le_mul_of_nonneg_right hB hε))

theorem central_size (hz : z 0 = assemble x h)
    (hx : ‖x i‖ ≤ B-1) (hh : ‖h i‖ ≤ 1)
    (u : Band (σ i.val) (r i.val)) :
    ‖z 0 i u‖ ≤ B := by
  rw [hz,assemble_apply]
  exact ((norm_add_le ..).trans (add_le_add hx (((h i).norm_coe_le_norm u).trans hh))).trans
    (by linarith)

theorem central_deviation (hz : z 0 = assemble x h)
    (hc : central (z 0) i = x i) (hh : ‖h i‖ ≤ ε^2)
    (u : Band (σ i.val) (r i.val)) :
    ‖z 0 i u - central (z 0) i‖ ≤ ε^2 := by
  rw [hc,hz,assemble_apply,add_sub_cancel_left]
  exact ((h i).norm_coe_le_norm u).trans hh

end Kirchhoff.Unified.Stage.PacketLoss
