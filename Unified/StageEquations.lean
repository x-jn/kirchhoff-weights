module

public import Unified.StageCommonSlot
public import Unified.StageForecast
public import Unified.TrialBridge

@[expose] public section

/-!
# Restricting an old orbit to the comparison slots

The hypothesis on the old orbit is a line at its own switch and
the chronological equations up to its last edge. At the shared
middle the old and retained readings coincide exactly.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Weights.Phase Finset
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R : ℝ} {e : ℕ → ℕ} {F G : Trace Label} {U : Label → ℕ → Op}
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Pair)

def Solved (a R : ℝ) (e : ℕ → ℕ) (K : ℕ)
    (F G : Trace Label) (U : Label → ℕ → Op) (b : c.Slot) (v : Plane) : Prop :=
  let i := c.slotLabel b
  let x := fun j => asPair.symm (X i j)
  let d := exponent a R F.base (F.friction (F.frequency i)) c.short c.long c.out G.duration
  if b.future then
    x b.inner ∈ line
      (adjugate (travel (U i) b.inner (futureStop c.short c.long e K M i))) v ∧
    ∀ j ∈ Ico b.inner (c.center M), x (j+1) = Passive.physical (U i) d j (x j)
  else
    x b.inner ∈ line (travel (U i) (pastStart c.short c.long e K i) b.inner) v ∧
    ∀ j < b.inner, x (j+1) = Passive.physical (U i) d j (x j)

theorem old_equations (hI : g.b.old = Forecast.oldLabels K M)
    (hX : ∀ i ∈ g.b.old, X i (c.center M) = g.t.z i)
    (b : c.Slot) {v : Plane} (hl : (c.slotLabel b).1+K+3 ≤ M/4)
    (hs : c.Solved X a R e K F G U b v) :
    c.OldEquations a R e K F G U b v (b.active (g.centerY c (c.prefixValues X) φ))
      (g.centerZ c X b) := by
  have hi := (Forecast.Start.old_anchor c b hl).2
  have hm : c.slotLabel b ∈ g.b.old := by rw [hI,Forecast.mem_old]; exact hl
  have hfix : b.active (g.centerY c (c.prefixValues X) φ) = X (c.slotLabel b) b.inner := by
    rw [g.center_anchor_old c X _ φ b hl (c.prefix_anchor X b),
      g.centerZ_before c X b _ (by rw [b.index_bound]; exact hi),b.index_bound]
  rw [hfix]
  have hh {j : ℕ} (hj : j ≤ c.center M) := c.model_prefix g X b hm (hX _ hm) hj
  refine ⟨hh hi.le (by split <;> exact le_rfl),?_⟩
  cases hb : b.future with
  | false =>
    simp only [Solved,hb,Bool.false_eq_true,↓reduceIte] at hs hh ⊢
    refine ⟨hs.1,?_⟩
    intro j hj
    rw [hh (Nat.le_trans hj hi.le) hj,hh (hj.trans hi).le hj.le]
    exact hs.2 _ hj
  | true =>
    simp only [Solved,hb,↓reduceIte] at hs hh ⊢
    refine ⟨hs.1,?_⟩
    intro j hj
    obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
    rw [hh hj₁ (Nat.le_succ_of_le hj₀),hh hj₁.le hj₀]
    exact hs.2 _ hj

end Kirchhoff.Unified.Stage.Restore.Clock
