module

public import Damping.SpectralOldTrial
public import Unified.PacketArcConserve

@[expose] public section

/-!
# Invariance of the old distance when the active chart is replaced

The auxiliary input and the enlarged trial have identical trimmed
active coordinates. Hence the price of this comparison contains no
factor proportional to the inverse correction budget.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Weights.Cluster
open Weights.Cluster.Extension (law base)
open Damping.Arcs (ceiling boost)
open scoped Classical

variable {σ σ₀ : Type} {p p₀ M N : ℕ} [NeZero p] [NeZero p₀]
    {c : Clock σ p N} {c₀ : Clock σ₀ p₀ M}
    {D : Label → Param} {r : Label → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {a : c.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support N))}
    {a₀ : c₀.PacketSystem (fun j => D j.val) (fun j => r j.val) (law ν (support M))}
    {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀]
    {z : X → c.Path} {z₀ : X₀ → c₀.Path}
    {κ : X → ℕ → Extension.Family (fun j => Band (D j) (r j)) (support N) → ℝ}
    {κ₀ : X₀ → ℕ → Extension.Family (fun j => Band (D j) (r j)) (support M) → ℝ}
    {L : ℕ → support N → ℝ} {L₀ : ℕ → support M → ℝ}
    {B B₀ C C₀ H η δ ε τ w m t E W : ℝ}
    {e : Fin N} {i j : c.Time e}
    {Z : ℝ → Extension.Family (fun j => Band (D j) (r j)) (support M)}
    {V : support M → Pair} {x : X} {x₀ : X₀}

local notation "n₀" => c.stamp e i
local notation "p₀" => Weights.Cluster.phase D r (a.ρ n₀)
local notation "A₀" => activeAt e.val
local notation "k₀" => c₀.marked a₀.start n₀
local notation "f₀" => a₀.error (z₀ x₀) (κ₀ x₀) n₀
local notation "v₀" => a₀.point (z₀ x₀) (κ₀ x₀) n₀

set_option maxHeartbeats 260000 in
theorem CommonFlight.invariant (u : CommonFlight a₀ a n₀)
    (q₀ : a₀.Trials z₀ κ₀ L₀ H B₀ C₀) (q : a.Trials z κ L H B C)
    (hl : c.marked a.start n₀ ∈ retained N A₀)
    (hL : ∀ j ∈ retained N A₀, L n₀ j = 1)
    (hs : boost H a.T * (ceiling H * (4 * initialBudget (L n₀) (fun j => tolerance (r j.val))
      (base (support M) (support N) v₀))) ≤ 1)
    (he : energy (law ν (support M)) a.β V f₀ = c₀.energyAt (z₀ x₀) n₀)
    (hpass : ∀ j ∉ retained M A₀, V j = v₀ j)
    (hgap : oldGap a₀ a (retained N A₀) (L n₀) 0 (z₀ x₀) (z x) (κ₀ x₀) (κ x) n₀ ≤
      (E+0+2)*W) :
    boost H a.T * (ceiling H * (4 * initialBudget (L n₀) (fun j => tolerance (r j.val))
      (base (support M) (support N) V))) ≤ 1 ∧
    Extension.gap ν (support M) (support N) (retained N A₀) (L n₀)
      (fun j => tolerance (r j.val)) a.β 0 V (a.point (z x) (κ x) n₀)
        f₀ (a.error (z x) (κ x) n₀) ≤ (E+0+2)*W := by
  have hv : energy (law ν (support M)) a.β v₀ f₀ = c₀.energyAt (z₀ x₀) n₀ := by
    rw [← u.beta]
    exact q₀.section_energy x₀ u.old
  have hp := Extension.outside (N := N) hpass
  constructor
  · rw [initialBudget_same hL hp]
    exact hs
  refine le_trans ?_ hgap
  rw [← u.distance (d := 0) q₀ q x₀ x hl]
  unfold Extension.gap
  rw [he,hv,passiveGap_same hp]

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
