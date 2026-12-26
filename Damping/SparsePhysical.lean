module

public import Damping.SparseMeasured
public import Unified.RestoreBands

@[expose] public section

/-!
# The actual products and duration bounds for physical recovery

All three functions in the incoming estimate refer to the same
stopped run. The trial also supplies the common lower and upper
bounds on its time intervals.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Directions
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Cascade.MarkedFrames (Block)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore

variable {σ : Type} {p M K W : ℕ} [NeZero p] {c : Clock σ p M}
    {a R β : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {y : Run}
    {V : ℕ → ℝ} {e : ℕ → ℕ} {μ α : ℝ} {q : Constants}
    {F G : Periods (S (p := p) (σ := σ))} {r : HalfStay.Route}

theorem tracked_of_run
    (u : PreparedTrial q a R α μ V c.short c.long e K W M (runTrace c β ω γ y)
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) r)
    (he : outgoing c.short c.long e = c.out)
    (hl : ∀ k j, Block (F k j))
    (hp : ∀ b : c.Slot, b.future = false →
      r.U (c.slotLabel b) (introEdge (c.slotLabel b)) =
        ofPairOp (F (c.m.kind b.edge) b.pair)) :
    let δ := fun i => Real.sqrt β * γ (ω i)
    c.TrackedPast q a R α μ V K W r F G (c.bandsAt a R β ω δ e K y)
      (c.transfer a R β ω δ y) (c.exponentAt a R δ y) :=
  tracked_of_measured (Q := G) u he hl hp

omit [NeZero p] in
theorem duration_of_run
    (u : PreparedTrial q a R α μ V c.short c.long e K W M (runTrace c β ω γ y)
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y) r)
    (he : outgoing c.short c.long e = c.out) :
    ∀ j < c.N, y.D j ∈ Set.Icc u.M⁻¹ u.T := by
  intro j hj
  have hj' : j < middle c.short c.long e M := by rw [common_middle,he]; exact hj
  exact ⟨u.trial.floor j hj',(u.trial.valid.times j hj').2⟩

end Damping.Sparse
