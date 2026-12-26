module

public import Unified.RetimingShot
public import Unified.BootstrapEstimate
public import Unified.BootstrapShot

@[expose] public section

/-!
# Preservation of the pure-radius estimate

Only actual signed times on each edge enter the bound. The radius
at integer arguments outside all these slices need not be invariant.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair)
open Weights.Inverse (Times NodeBound width)
open Bootstrap (pureWeight evaluate Parameters Reference ExternalSize)

variable {σ : Type} {p M : ℕ} {c c' : Clock σ p M} (h : Retiming c c')
    {a R β α μ E d T D : ℝ} {ω δ : Label → ℝ} {V : ℕ → ℝ}

private theorem bound_of_eq {L L' : UniformInverse.Layout (K p σ) (Fin M)}
    {w w' : Fin M → ℤ → ℝ} {x : L.States S} {x' : L'.States S}
    {q : Parameters L Pair} {q' : Parameters L' Pair}
    {Y : Reference L S Pair} {Y' : Reference L' S Pair}
    (hm : L' = L) (hx : HEq x' x) (hq : HEq q' q) (hY : HEq Y' Y)
    (hw : ∀ e (i : Times L e), w' e i.val = w e i.val)
    (hy : NodeBound L I α w (x - evaluate Y q) D) :
    NodeBound L' I α w' (x' - evaluate Y' q') D := by
  subst L'
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hY
  intro e i j
  rw [width, hw e i]
  exact hy e i j

private theorem ref_heq {L L' : UniformInverse.Layout (K p σ) (Fin M)}
    (hm : L' = L) (φ : ∀ k : K p σ, ℤ → Pair → S k → Pair) :
    HEq (show Reference L' S Pair from fun e i => φ (L'.kind e) i.val)
      (show Reference L S Pair from fun e i => φ (L.kind e) i.val) := by
  subst L'
  rfl

private theorem external_of_eq {L L' : UniformInverse.Layout (K p σ) (Fin M)}
    {Y : Reference L S Pair} {Y' : Reference L' S Pair} {Q : Set Pair}
    (hm : L' = L) (hY : HEq Y' Y) (he : ExternalSize Y I α D Q) :
    ExternalSize Y' I α D Q := by
  subst L'
  obtain rfl := eq_of_heq hY
  exact he

variable [NeZero p]

include h

theorem pureWeight_at (a R : ℝ) (V : ℕ → ℝ) (e : Fin M) (i : c.Time e) :
    pureWeight c'.m a R V c'.short c'.long c'.out e i.val =
      pureWeight c.m a R V c.short c.long c.out e i.val := by
  unfold pureWeight
  rw [h.m]
  exact h.radius a R V (c.stamp_le e i)

theorem shot_nodeBound (y : c.Shot a R β α μ E d T ω δ)
    (φ : ∀ k : K p σ, ℤ → Pair → S k → Pair)
    (hy : NodeBound c.m I α (pureWeight c.m a R V c.short c.long c.out)
      (y.z.1 - evaluate (fun e i => φ (c.m.kind e) i.val) (c.parameters β y.ε y.z)) D) :
    NodeBound c'.m I α (pureWeight c'.m a R V c'.short c'.long c'.out)
      ((h.shot y).z.1 - evaluate (fun e i => φ (c'.m.kind e) i.val)
        (c'.parameters β (h.shot y).ε (h.shot y).z)) D :=
  bound_of_eq h.m (h.shot_active y) (h.shot_parameters y) (ref_heq h.m φ)
    (h.pureWeight_at a R V) hy

def reindexReference (Y : Reference c.m S Pair) : Reference c'.m S Pair :=
  cast (congrArg (fun L => Reference L S Pair) h.m.symm) Y

theorem reindexReference_heq (Y : Reference c.m S Pair) : HEq (h.reindexReference Y) Y :=
  cast_heq _ _

theorem reference_external {Y : Reference c.m S Pair} {Q : Set Pair}
    (he : ExternalSize Y I α D Q) : ExternalSize (h.reindexReference Y) I α D Q :=
  external_of_eq h.m (h.reindexReference_heq Y) he

theorem shot_referenceBound (y : c.Shot a R β α μ E d T ω δ) {Y : Reference c.m S Pair}
    (hy : NodeBound c.m I α (pureWeight c.m a R V c.short c.long c.out)
      (y.z.1 - evaluate Y (c.parameters β y.ε y.z)) D) :
    NodeBound c'.m I α (pureWeight c'.m a R V c'.short c'.long c'.out)
      ((h.shot y).z.1 - evaluate (h.reindexReference Y)
        (c'.parameters β (h.shot y).ε (h.shot y).z)) D :=
  bound_of_eq h.m (h.shot_active y) (h.shot_parameters y) (h.reindexReference_heq Y)
    (h.pureWeight_at a R V) hy

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
