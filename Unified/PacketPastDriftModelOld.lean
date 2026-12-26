module

public import Unified.PacketSampleRetained
public import Unified.BootstrapDrift

@[expose] public section

/-!
# Transport of the source drift on a retained edge

Both readings keep the original active set. The pure weight at the
departure uses the generation of that edge, even on its last step.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Cascade Weights.Cluster
open Bootstrap (pureWeight EdgeDrift)
open Damping.Waits (nodeGen_of_edge err)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

theorem departure_weight (a R : ℝ) (U : ℕ → ℝ)
    {e : Fin M} {i j : c.Time e} (hij : j.val = i.val+1) :
    pureWeight c.m a R U c.short c.long c.out e i.val = err U R a (e.val/4) :=
  congrArg (err U R a) (nodeGen_of_edge c.short c.long c.out
    (c.stamp_mem e i).1 (c.stamp_lt hij))

variable {σ₀ : Type} {p₀ N : ℕ} [NeZero p₀]
    {c₀ : Clock σ₀ p₀ N}
    {D : support N → Param} {r : support N → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c₀.PacketSystem D r ν} {y : c₀.Path} {l : ℕ → Packets D r → ℝ}
    {a R V : ℝ} {U : ℕ → ℝ}

theorem RetainedClock.reindex_drift (h : RetainedClock c₀ c)
    (hd : EdgeDrift (g.sourceParams y l)
      (pureWeight c₀.m a R U c₀.short c₀.long c₀.out) V)
    (e : Fin M) (he : e.val < N) (i j : c.Time e) (hij : j.val = i.val+1) :
    dist (g.edgeReading y l e.val (c.stamp e i)) (g.edgeReading y l e.val (c.stamp e j)) ≤
      pureWeight c.m a R U c.short c.long c.out e i.val * V := by
  rw [h.old_reading g y l e he i,h.old_reading g y l e he j]
  have hi : (h.oldTime e he j).val = (h.oldTime e he i).val + 1 := hij
  have hs := hd ⟨e.val,he⟩ (h.oldTime e he i) (h.oldTime e he j) hi
  rw [departure_weight (c := c₀) (e := ⟨e.val,he⟩) a R U hi] at hs
  rw [departure_weight (c := c) (e := e) a R U hij]
  exact hs

end Kirchhoff.Unified.Stage.Restore.Clock
