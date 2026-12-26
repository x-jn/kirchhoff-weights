module

public import Weights.ClusterEnvelope
public import Weights.ClusterStage
public import Damping.TransferWindow

@[expose] public section

/-!
# Marked coefficients in the physical waiting schedule

The frequency ratio and the drag used at an edge agree exactly with
the scalar ratios of its reference comparison. Both are read at the
same point of the spectral window.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (ups)
open Damping.Transfer.Modal (relative decay)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
  {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
  {a R m T β : ℝ}
  (F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R a i.1))
  (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
  (hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R a i.1))
  (hN : 0 < c.N) (θ : ℕ → ℝ) (hs : Schedule a R (ups γ R a m) c.short c.long)

omit [NeZero p] in
include hs in
theorem unit_abs (i : ℕ) :
    |timeUnit a R c.short c.long c.out i| ≤ 1 := by
  rw [abs_of_pos (timeUnit_pos hs c.out i)]
  exact inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le hs.scale (one_le_pow₀ hs.growth.le))

theorem marked_parameters (e : Fin M) (i j : c.Time e) (hj : j.val = i.val+1)
    (l : Label) (hl : l ∈ activeAt e.val) :
    (c.stageSystem F hb hβ hT hd hN θ hs).labelRate (c.stamp e i) l =
      relative a R (e.val/4) d l ∧
    (c.stageSystem F hb hβ hT hd hN θ hs).labelDrag (c.stamp e i) l =
      decay a R β (e.val/4) d γ l := by
  have h := active_subset e.isLt hl
  rw [PacketSystem.labelRate,PacketSystem.labelDrag,byLabel,byLabel,dite_eq_left h,dite_eq_left h]
  change d l * timeUnit a R c.short c.long c.out (c.stamp e i) = _ ∧
    (2 * Real.sqrt β * γ (d l)) * timeUnit a R c.short c.long c.out (c.stamp e i) / 2 = _
  rw [timeUnit_edge,wholeEdge_eq (c.stamp_mem e i).1 (c.stamp_lt hj),relative,decay]
  constructor <;> ring

end Kirchhoff.Unified.Stage.Restore.Clock
