module

public import Damping.SpectralOldPrefix
public import Damping.SpectralBounds
public import Weights.ClusterEnvelope

@[expose] public section

/-!
# The same active frequencies on two nested supports
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Weights.Cluster.Extension (law)
open scoped Classical

variable {σ σ₀ : Type} {p p₀ M N : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p N} {c₀ : Clock σ₀ p₀ M}
    {D : Label → Param} {r : Label → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support N))}
    {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M))}
    {A : Finset Label} {n : ℕ} {b R H ψ ε : ℝ} {η : Label → ℝ}

omit [NeZero p] in
theorem active_one {b₀ : ℕ} (h : c.owner n = b₀) :
    ∀ j ∈ retained N (activeAt b₀),
      stageWeight R b c.short c.long c.out (support N) n j = 1 := by
  have hh : wholeEdge c.short c.long c.out n = b₀ := h
  intro j hj
  rw [stageWeight,hh]
  exact Damping.Clusters.Narrow.edgeWeight_active ((mem_retained _).mp hj)

omit [∀ j, IsProbabilityMeasure (ν j)] in
theorem CommonFlight.equal_rates (h : CommonFlight a₀ a n)
    (hA : A ⊆ support M) (j : Label) (hj : j ∈ A) :
    a₀.labelRate n j = a.labelRate n j ∧ a₀.labelDrag n j = a.labelDrag n j := by
  let k : support M := ⟨_,hA hj⟩
  let k' : support N := ⟨_,h.inclusion (hA hj)⟩
  unfold labelRate labelDrag
  rw [h.scale,byLabel_apply _ k,byLabel_apply _ k',byLabel_apply _ k,byLabel_apply _ k']
  exact ⟨rfl,rfl⟩

omit [∀ j, IsProbabilityMeasure (ν j)] in
theorem CommonFlight.rates (h : CommonFlight a₀ a n)
    (hA : A ⊆ support M) (he : ε ≤ ψ)
    (hrate : ∀ k ∈ A, |a.labelRate n k| ≤ H)
    (hdrag : ∀ k ∈ A, a.labelDrag n k ∈ Icc 0 H)
    (hρ : ∀ k ∈ A, |a.labelRate n k - η k| ≤ ε)
    (hd : ∀ k ∈ A, a.labelDrag n k ≤ ε) (hunit : |a.ρ n| ≤ 1) :
    (∀ k ∈ A, |a₀.labelRate n k| ≤ H) ∧
    (∀ k ∈ A, a₀.labelDrag n k ∈ Icc 0 H) ∧
    (∀ k ∈ A, |a₀.labelRate n k - η k| ≤ ψ) ∧
    (∀ k ∈ A, a₀.labelDrag n k ≤ ψ) ∧ |a₀.ρ n| ≤ 1 := by
  have hp := h.equal_rates hA
  refine ⟨fun k hk => ?_,fun k hk => ?_,fun k hk => ?_,fun k hk => ?_,by rwa [h.scale]⟩
  · rw [(hp k hk).1]; exact hrate _ hk
  · rw [(hp k hk).2]; exact hdrag _ hk
  · rw [(hp k hk).1]; exact (hρ _ hk).trans he
  rw [(hp k hk).2]; exact (hd _ hk).trans he

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
