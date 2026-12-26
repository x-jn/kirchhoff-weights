module

public import Unified.PacketSampleState
public import Unified.PacketSamplePassive
public import Unified.PacketArcSource

@[expose] public section

/-!
# The two central coordinates before the packet transfer

The reconstructed position vanishes at the source label. Its
velocity is retained with the orientation of the section.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Finset

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}

namespace PacketSystem

variable {D : support M → Param} {r : support M → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)

def sampleX (s : ℕ) := byLabel (position (g.arc z κ s))
def sampleV (s : ℕ) := byLabel (Weights.Cluster.velocity (g.arc z κ s))

theorem sample_zero (s : ℕ) (l : Label) :
    (g.sampleX z κ s l 0,g.sampleV z κ s l 0) = g.pointAt z κ l s := by
  by_cases hl : l ∈ support M
  · let j : support M := ⟨l,hl⟩
    change (g.sampleX z κ s j.val 0,g.sampleV z κ s j.val 0) = g.pointAt z κ j.val s
    rw [sampleX,sampleV,byLabel_apply,byLabel_apply,g.pointAt_mem]
    exact congrFun (g.initialPoint z κ s) j
  rw [g.pointAt_off _ _ _ hl,sampleX,sampleV,byLabel,byLabel,dite_eq_right hl,dite_eq_right hl]
  rfl

theorem sample_active (hz : c.Matches z) (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    (g.sampleX z κ (c.stamp e i) (c.label e i j) 0,
      g.sampleV z κ (c.stamp e i) (c.label e i j) 0) = z.1 e i j := by
  rw [g.sample_zero,pointAt,dite_eq_left (active_subset e.isLt (c.label_active e i j))]
  exact g.point_active z κ hz e i j _

theorem sample_position {s : ℕ} (hs : s ≤ c.N) :
    g.sampleX z κ s (c.omitted s) 0 = 0 := by
  have hp := (congrFun (g.trimmed z κ hs) (c.marked g.start s)).trans
    (c.packetPath_zero g.start z κ hs)
  rw [← c.marked_val g.start hs]
  have h := g.sample_zero z κ s (c.marked g.start s).val
  rw [g.pointAt_mem] at h
  exact (congrArg Prod.fst h).trans (congrArg Prod.fst hp)

variable {g} {X : Type*} [TopologicalSpace X] {y : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {H B C d : ℝ}
    {L : ℕ → support M → ℝ}

theorem Trials.sample_positive (q : g.Trials y k L H B C) (x : X)
    {s : ℕ} (hs : s < c.N) (hθ : g.θ s = 1)
    (hr : d^2 + energyFactor g.β H * (∑ j, tolerance (r j)) ≤ c.margin g.β (y x) s)
    (ht : tolerance (r (c.marked g.start s)) ≤ d) :
    0 ≤ g.sampleV (y x) (k x) s (c.omitted s) 0 := by
  have hh := q.signed_centre x hs hr ht
  rw [hθ,one_mul,g.initialPoint] at hh
  rw [← c.marked_val g.start hs.le]
  have h := g.sample_zero (y x) (k x) s (c.marked g.start s).val
  rw [g.pointAt_mem] at h
  exact hh.trans_eq (congrArg Prod.snd h).symm

end PacketSystem
end Kirchhoff.Unified.Stage.Restore.Clock
