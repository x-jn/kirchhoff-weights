module

public import Damping.SpectralOldHistory
public import Weights.ClusterActive

@[expose] public section

/-!
# The retained packet at every node, including the last middle

The actual packet is the full damped transfer of the original seed
at each parameter. The deviation is measured in the uniform norm
on the closed parameter ball, even away from the spectral support.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster (transfer_apply)
open Finset

variable {σ : Type} {p M i N : ℕ} [NeZero p] {c : Clock σ p M}
    {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {a : c.PacketSystem D r ν} {ρ : ℕ → ℝ} {B F H C : ℝ}
    {X : Type*} [TopologicalSpace X] {z : X → c.Path}
    {κ : X → ℕ → Packets D r → ℝ} {L : ℕ → support M → ℝ}

namespace Trials

variable (q : a.Trials z κ L H B C) (x : X)
include q

theorem terminal_packet (hi : i ≤ c.N) (j : support M) :
    ‖a.arc (z x) (κ x) i 0 j - ContinuousMap.const _ (a.point (z x) (κ x) i j)‖ ≤
      tolerance (r j) := by
  rw [arc,Candidate.trajectory_initial,point,assemble,add_sub_cancel_left]
  exact q.inside x i hi j

theorem terminal_energy
    (u : (c.packetPath (z x) (κ x)).Agreement a.elastic a.damping a.time (c.marked a.start) a.θ c.N)
    (hi : i ≤ c.N) :
    energy ν a.β 0 (a.arc (z x) (κ x) i 0) ≤ H := by
  have h₀ : (c.packetPath (z x) (κ x)).value 0 ≤ H := (q.window x).energy 0 a.start
  rw [arc,u.node_energy i hi]
  induction i with
  | zero => exact h₀
  | succ i ih =>
    have hh := ((c.packetPath (z x) (κ x)).trajectory_solves a.elastic a.damping a.time
      (c.marked a.start) a.θ i).mono (Icc_subset_Icc_right (a.phaseTime_mem (z x) (κ x) i).2)
    have he := hh.loss_nonneg (u.duration_pos i hi).le (a.damping i)
    exact (le_add_of_nonneg_right he).trans ((u.budget i hi).trans_le (ih (Nat.le_of_succ_le hi)))

theorem terminal_central
    (u : (c.packetPath (z x) (κ x)).Agreement a.elastic a.damping a.time (c.marked a.start) a.θ c.N)
    (hi : i ≤ c.N) (j : support M) : ‖a.point (z x) (κ x) i j‖ ≤ 2 * H := by
  have b := (q.window x).profile 0 a.start
  have he := b.total (q.terminal_energy x u hi)
  rw [arc,Candidate.trajectory_initial,strain_zero,kinetic_zero,← sum_add_distrib] at he
  let v := a.point (z x) (κ x) i
  let g := a.error (z x) (κ x) i
  have hs : position2 ν (assemble v g) j + velocity2 ν (assemble v g) j ≤ H * H :=
    (single_le_sum (f := fun l => position2 ν (assemble v g) l + velocity2 ν (assemble v g) l)
      (fun l _ => add_nonneg (position2_nonneg ν _ l) (velocity2_nonneg ν _ l))
      (mem_univ j)).trans he
  have hh := ((pair_average ν v (h := g) (κ := fun l => tolerance (r l))
    (q.inside x i hi) j).1).trans hs
  have hu := pow_le_pow_left₀ (tolerance_pos (r j)).le (tolerance_le_one _) 2
  change ‖v j‖ ≤ _
  nlinarith only [hh,hu,b.one,norm_nonneg (v j)]

theorem terminal_envelope
    (u : (c.packetPath (z x) (κ x)).Agreement a.elastic a.damping a.time (c.marked a.start) a.θ c.N)
    (hi : i ≤ c.N) (j : support M) :
    ‖a.arc (z x) (κ x) i 0 j‖ ≤ 2 * H + tolerance (r j) := by
  have hn := (norm_nonneg _).trans (q.terminal_central x u hi j)
  refine (ContinuousMap.norm_le _ (add_nonneg hn (tolerance_pos _).le)).mpr ?_
  intro v
  rw [arc,Candidate.trajectory_initial,assemble_apply]
  exact (norm_add_le _ _).trans (add_le_add (q.terminal_central x u hi j)
    (((a.error (z x) (κ x) i j).norm_coe_le_norm v).trans (q.inside x i hi j)))

theorem terminal_transfer
    (u : (c.packetPath (z x) (κ x)).Agreement a.elastic a.damping a.time (c.marked a.start) a.θ c.N)
    (hi : i ≤ c.N) (hN : N ≤ c.N) (hT : a.T ≤ F) (hF : Damping.Arcs.ceiling H ≤ F)
    (hr : ∀ s < i, a.ρ s = ρ s) (j : support M) (v : Band (D j) (r j)) :
    a.arc (z x) (κ x) i 0 j v =
      Weights.Cluster.transfer ((q.physical x hN hT hF).regular ρ) v i (a.seedAt (z x) (κ x) j.val) := by
  let y := c.packetPath (z x) (κ x)
  have h := q.physical x hN hT hF
  have he : a.point (z x) (κ x) i j =
      Weights.Cluster.transfer (h.regular ρ) (D j) i (a.seedAt (z x) (κ x) j.val) := by
    rw [point,seedAt_mem,point,Candidate.state_zero]
    refine ((y.realizes a.elastic a.damping a.time (c.marked a.start) a.θ u.duration_pos u.sign
      u.margin u.position u.other u.budget u.crossing).1 i hi j).trans ?_
    apply node_congr
    intro s hs t ht
    have hu := scaled_mem (a.phaseTime_mem (z x) (κ x) s).1 (Ico_subset_Icc_self ht)
    have hv := Icc_subset_Icc_right (a.phaseTime_mem (z x) (κ x) s).2 hu
    simp only [packed,hr s hs,phaseTime,phaseField,Candidate.extended,y]
    unfold phaseTime at hv
    rw [Damping.Arcs.extend_eq _ hv]
  rw [arc,Candidate.trajectory_initial,assemble_apply]
  let v₀ := a.seedAt (z x) (κ x) j.val
  change a.point (z x) (κ x) i j + a.error (z x) (κ x) i j v =
    Weights.Cluster.transfer (h.regular ρ) v i v₀
  rw [he,a.error_deviations _ _ h hr]
  change Weights.Cluster.transfer (h.regular ρ) (D j) i v₀ +
    (Weights.Cluster.transfer (h.regular ρ) v i v₀ -
      Weights.Cluster.transfer (h.regular ρ) (D j) i v₀) = _
  abel

end Trials

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

