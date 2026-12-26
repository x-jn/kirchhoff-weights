module

public import Unified.RetimingShot
public import Unified.RetimingBands

@[expose] public section

/-!
# Reindexing the signed endpoint conditions
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Trial.Active (Periods)
open Weights.Inverse (Bands OnLines)

variable {σ : Type} {p M : ℕ}
    {P Q : Periods (S (p := p) (σ := σ))}

private theorem lines_of_eq {L L' : UniformInverse.Layout (K p σ) (Fin M)}
    {A : Bands L S} {A' : Bands L' S} {Y Z : L.States S} {Y' Z' : L'.States S}
    (hm : L' = L) (ha : HEq A' A) (hy : HEq Y' Y) (hz : HEq Z' Z)
    (hl : OnLines L I P Q A Y Z) :
    OnLines L' I P Q A' Y' Z' := by
  subst L'
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hz
  exact hl

variable [NeZero p] {c c' : Clock σ p M} (h : Retiming c c')
    {a R β α μ E d T : ℝ} {ω δ : Label → ℝ} {e e' : ℕ → ℕ} {K : ℕ}
    (y : c.Shot a R β α μ E d T ω δ)

include h

def reindexState (Y : c.State) : c'.State := cast (congrArg (fun L => L.States S) h.m.symm) Y

theorem reindexState_heq (Y : c.State) : HEq (h.reindexState Y) Y := cast_heq _ _

theorem shot_bandProducts (he : ∀ j < M, e j = e' j) (K : ℕ) :
    c'.bandProducts e' K (c'.reduced a R β ω δ (h.shot y).r) =
      c.bandProducts e K (c.reduced a R β ω δ y.r) := by
  rw [h.shot_reduced y]
  exact h.bandProducts he K _

theorem shot_onLines (he : ∀ j < M, e j = e' j) {Y : c.State}
    (hl : OnLines c.m I P Q (c.bandProducts e K (c.reduced a R β ω δ y.r)) Y y.z.1) :
    OnLines c'.m I P Q (c'.bandProducts e' K (c'.reduced a R β ω δ (h.shot y).r))
      (h.reindexState Y) (h.shot y).z.1 :=
  lines_of_eq h.m (heq_of_eq (h.shot_bandProducts y he K)) (h.reindexState_heq Y)
    (h.shot_active y) hl

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
