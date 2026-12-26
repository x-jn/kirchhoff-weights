module

public import Unified.PacketSampleJump
public import Damping.SpectralOldReading

@[expose] public section

/-!
# Pullback of a retained reading, including the right endpoint

The edge index and the time index are independent arguments at a
middle. No choice of the outgoing owner is used there.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

def edgeReading (m s : ℕ) : Pair :=
  Weights.Cluster.parameters ν (retained M (activeAt m)) g.β (g.point z κ s) (g.error z κ s)

theorem edgeReading_eq (e : Fin M) (i : c.Time e) :
    g.edgeReading z κ e.val (c.stamp e i) = g.sourceParams z κ e i := by
  rw [sourceParams,packetActive_eq]
  rfl

end PacketSystem

namespace RetainedClock

open Damping.Waits (incoming)

variable {σ₀ : Type} {p₀ N : ℕ} [NeZero p₀]
    {c₀ : Clock σ₀ p₀ N} (h : RetainedClock c₀ c)

include h

theorem left_eq (e : Fin M) (he : e.val < N) :
    c₀.m.left ⟨e.val,he⟩ = c.m.left e := h.out _ he

theorem right_eq (e : Fin M) (he : e.val < N) :
    c₀.m.right ⟨e.val,he⟩ = c.m.right e := by
  change incoming c₀.short c₀.long (e.val+1) = incoming c.short c.long (e.val+1)
  rw [h.short,h.long]

def oldTime (e : Fin M) (he : e.val < N) (i : c.Time e) : c₀.Time ⟨e.val,he⟩ :=
  ⟨i.val,by rw [h.left_eq,h.right_eq]; exact i.property⟩

theorem oldTime_val (e : Fin M) (he : e.val < N) (i : c.Time e) :
    (h.oldTime e he i).val = i.val := rfl

theorem stamp_oldTime (e : Fin M) (he : e.val < N) (i : c.Time e) :
    c₀.stamp ⟨e.val,he⟩ (h.oldTime e he i) = c.stamp e i := by
  rw [c₀.stamp_eq,c.stamp_eq,h.oldTime_val,h.left_eq,h.center he.le]

variable {D : support N → Param} {r : support N → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (a : c₀.PacketSystem D r ν) (y : c₀.Path) (l : ℕ → Packets D r → ℝ)

theorem old_reading (e : Fin M) (he : e.val < N) (i : c.Time e) :
    a.edgeReading y l e.val (c.stamp e i) =
      a.sourceParams y l ⟨e.val,he⟩ (h.oldTime e he i) := by
  rw [← a.edgeReading_eq,h.stamp_oldTime]

end RetainedClock
end Kirchhoff.Unified.Stage.Restore.Clock
