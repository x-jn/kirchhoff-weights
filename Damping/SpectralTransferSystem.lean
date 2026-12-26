module

public import Damping.SpectralTransfer
public import Damping.SpectralTrialControl
public import Weights.ClusterStage

@[expose] public section

/-!
# Actual transfers at every tested label

The support restriction used to solve a finite packet equation is
removed for the line tests. The extended table retains the packet
matrices on the support, so it also retains the endpoint products of
the finite matching problem.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Set MeasureTheory Cascade Weights.Cluster
open Cascade.Directions (Op ofPairOp)
open Damping.Clusters (Narrow phaseWindow)
open Damping.Clusters.Narrow (centres)
open Damping.Clusters.Transfer (table table_centre table_det exponent_centre)
open Damping.Waits (ups nodeGen)
open scoped Classical

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  (g : c.PacketSystem D r ν)

def external (a R β : ℝ) (γ : ℝ → ℝ) (d : Label → ℝ)
    (z : c.Path) (κ : ℕ → Packets D r → ℝ) :=
  table a R β γ d c.short c.long c.out c.N (g.phasePeriod z κ)

theorem external_apply (a R β : ℝ) (γ : ℝ → ℝ) (d : Label → ℝ)
    (z : c.Path) (κ : ℕ → Packets D r → ℝ) (j : Label) {u : ℕ} (hu : u < c.N) :
    g.external a R β γ d z κ j u =
      ofPairOp (Damping.Transfer.reduced (Real.sqrt β * γ (d j) / d j) (g.phasePeriod z κ u)
        (d j / Damping.Waits.freq R a (nodeGen c.short c.long c.out u))) :=
  Damping.Clusters.Transfer.table_eq hu j

theorem external_det (a R β : ℝ) (γ : ℝ → ℝ) (d : Label → ℝ)
    (z : c.Path) (κ : ℕ → Packets D r → ℝ) (j : Label) (u : ℕ) :
    (g.external a R β γ d z κ j u).det = 1 := by
  by_cases hu : u < c.N
  · rw [g.external_apply _ _ _ _ _ _ _ _ hu]
    exact Damping.Arcs.Rop.det_plane (g.phaseField_continuous z κ u)
      (g.phaseTime_mem z κ u).1 _ _
  rw [external,table,Damping.Transfer.plane,ite_eq_right hu]
  change LinearMap.det ((1 : Op).toLinearMap) = 1
  rw [ContinuousLinearMap.toLinearMap_one,map_one]

end PacketSystem

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
  {a R m T β : ℝ} (F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R a i.1))
  (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
  (hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R a i.1))
  (hN : 0 < c.N) (θ : ℕ → ℝ) (hs : Schedule a R (ups γ R a m) c.short c.long)
  (z : c.Path) (κ : ℕ → Packets (centres β γ d (support M))
    (fun j => Damping.Waits.freq R a j.val.1) → ℝ)


theorem stage_external (j : Label) (hj : j ∈ support M) :
    (c.stageSystem F hb hβ hT hd hN θ hs).external a R β γ d z κ j = (c.stageSystem F hb hβ hT hd hN θ hs).matrix z κ j := by
  have he := table_centre (N := c.N) hb.le
    (fun i => F.dissipative_truncated hβ hd (support M) (timeUnit_pos hs c.out i).le)
    hT (c.marked hN) θ (c.packetPath z κ)
    (show timeUnit a R c.short c.long c.out = _ by rfl) ⟨j,hj⟩
  funext i
  rw [PacketSystem.matrix,dite_eq_left hj]
  exact congrFun he i

theorem stage_exponent (b : c.Slot) (u : ℕ) :
    (c.stageSystem F hb hβ hT hd hN θ hs).exponent z κ b u =
      (Real.sqrt β * γ (d (c.slotLabel b)) / Damping.Waits.freq R a (nodeGen c.short c.long c.out u)) *
        (c.stageSystem F hb hβ hT hd hN θ hs).phaseTime z κ u := by
  have he : 1 ≤ d (c.slotLabel b) :=
    (Damping.Clusters.phaseWindow_bounds F.regular (F.high _)).2.1 (hd _)
  exact exponent_centre hb.le
    (fun i => F.dissipative_truncated hβ hd (support M) (timeUnit_pos hs c.out i).le)
    hT (c.marked hN) θ (c.packetPath z κ)
    (show timeUnit a R c.short c.long c.out = _ by rfl)
    ⟨_,c.slotLabel_mem b⟩ u (zero_lt_one.trans_le he).ne'

end Kirchhoff.Unified.Stage.Restore.Clock
