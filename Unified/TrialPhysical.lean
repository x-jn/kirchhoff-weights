module

public import Unified.TrialModel
public import Unified.RestoreRoles

@[expose] public section

/-! # A priori estimates on a physical prefix, read in the extended clock -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Weights.Inverse Bootstrap
open Cascade.Directions (Pair)
open Forecast (Parameter)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α β D : ℝ} {V ε : ℕ → ℝ}
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)

def prefixTable : Reference c.before.m S Parameter :=
  fun e i => φ e.castSucc i.val

theorem prefix_stamp (e : Fin M) (i : c.before.Time e) :
    c.stamp e.castSucc i = c.before.stamp e i :=
  (c.stamp_eq e.castSucc i).trans (c.before.stamp_eq e i).symm

/-- The old estimate is used only on the old nodes. All coordinates,
including the first and last internal ones, have their physical value. -/
theorem follows_physical {z : c.before.Path}
    (hm : c.before.Matches z)
    (hy : NodeBound c.before.m I α (pureWeight c.before.m a R V c.short c.long c.out)
      (z.1 - evaluate (c.prefixTable φ) (c.before.parameters β ε z)) D) :
    c.follows (fun l s => c.before.state β ε z s l) φ (c.before.parameters β ε z)
      a R α D V := by
  intro e i j
  have he : c.prefixValues (fun l s => c.before.state β ε z s l) e.castSucc i j =
      z.1 e i j := (congrArg (fun s => c.before.state β ε z s (c.before.label e i j))
        (c.prefix_stamp e i)).trans (c.before.state_active β ε hm e i j)
  exact (congrArg (fun w => ‖w - φ e.castSucc i.val (c.before.parameters β ε z e i) j‖)
    he).le.trans (hy e i j)

theorem follows_empty (c : Clock σ p (0+1))
    (X : Label → ℕ → Pair) (φ : ∀ e : Fin (0+1), ℤ → Parameter → c.Axis e → Pair)
    (q : Parameters c.before.m Parameter) (a R α D : ℝ) (V : ℕ → ℝ) :
    c.follows X φ q a R α D V := by
  intro e
  exact Fin.elim0 e

end Kirchhoff.Unified.Stage.Restore.Clock
