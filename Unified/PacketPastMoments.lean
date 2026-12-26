module

public import Unified.PacketPastArc
public import Unified.PacketPastWindow
public import Weights.ClusterStage

@[expose] public section

/-!
# Physical realization of the fast-arc hypotheses

This uses the same weights and laws as the shooting map at all
nonterminal steps. Only the damping, the frequency box and the
upper bounds for the windows enter.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Cascade Weights.Cluster Damping.Clusters
open Damping.Waits (ups)

variable {σ : Type} {p N : ℕ} {c : Clock σ p N}
    {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
    {a R M L H T β : ℝ}
    (F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R a i.1))
    (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
    (hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R a i.1))
    (hN : 0 < c.N) (θ : ℕ → ℝ) (hs : Schedule a R (ups γ R a M) c.short c.long)

theorem stage_moments
    (hf : Damping.Sparse.FrequencyBox a R β M L H d γ (ups γ R a M) c.short c.long)
    (hsmall : Real.sqrt β ≤ 1/2)
    (hcap : ∀ i, F.windows.hi i ≤ M * Damping.Waits.freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * Damping.Waits.freq R a (m/4)) :
    (c.stageSystem F hb hβ hT hd hN θ hs).Moments H
      (stageWeight R a c.short c.long c.out (support N)) := by
  intro i _ j
  simp only [stageSystem,timeUnit_edge]
  exact F.edge_moments hβ hd hf hsmall hcap hact (support N)
    (wholeEdge c.short c.long c.out i) j

theorem small_sqrt_reference : Real.sqrt (1/2000) ≤ 1/2 := by
  rw [Real.sqrt_le_iff]
  norm_num

end Kirchhoff.Unified.Stage.Restore.Clock
