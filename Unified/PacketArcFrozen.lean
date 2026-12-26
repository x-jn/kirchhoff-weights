module

public import Unified.PacketArcFrozenRoot
public import Unified.PacketArcIdeal
public import Unified.PacketArcView
public import Unified.PacketSampleOffset

@[expose] public section

/-!
# The new-edge comparison at the measured parameter

At launch the measured parameter makes the marked active pairs
agree exactly. Only the drift of the first parameter, the frequency
error and the actual damping enter the output estimate.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Aligned ceiling)
open Stage.Restore (support)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {H T τ u σ m β θ t ε : ℝ} {i l : A} {p : Packets D r} {Z : ℝ → Packets D r}
  {x : Modal.Mark.Chart ↥A} {η : Label → ℝ} {q : Pair} {low : support M}
  (a : PacketFace A (ceiling H) T τ u σ m l ν β p Z t)
  (b : IdealStop A H T τ u σ m q.1 q.2 θ i l η x)

theorem frozen_state (hi : i.val = low.val)
    (h : ChartAt low i (labelIndex a.included) (replaceV low (central (Z 0)) 0) x)
    (hθ : |θ| = 1) (hs : 0 ≤ θ*(central (Z 0) low).2)
    (hq : q = reading ν (retained M A) β (Z 0)) :
    a.signal.state 0 = b.signal.state 0 := by
  have hi' : b.signal.state 0 = Damping.Arcs.start i θ q.1 q.2 x := b.initial
  rw [a.state,hi',hq]
  exact (labelIndex_section a.included hi).reading h hθ hs


theorem frozen (hi : i.val = low.val)
    (h : ChartAt low i (labelIndex a.included) (replaceV low (central (Z 0)) 0) x)
    (hθ : |θ| = 1) (hs : 0 ≤ θ*(central (Z 0) low).2)
    (hq : q = reading ν (retained M A) β (Z 0))
    (hρ : ∀ j ∈ A, |byLabel (rate p) j - η j| ≤ ε)
    (hd : ∀ j ∈ A, byLabel (drag p) j ≤ ε)
    (hv : ∀ s ∈ Icc 0 T, |(reading ν (retained M A) β (Z s)).1 - q.1| ≤ ε) :
    Aligned A T ε (byLabel (rate p)) (byLabel (drag p)) η 0
      a.signal.c b.signal.c a.signal.x a.signal.v b.signal.x b.signal.v := by
  have he := (abs_nonneg _).trans (hρ _ l.property)
  refine ⟨he,hρ,?_,Damping.Arcs.sample_deviation ?_,?_⟩
  · intro j hj
    rw [Pi.zero_apply,sub_zero,abs_of_nonneg (a.active.damp _ hj)]
    exact hd j hj
  · change ‖a.signal.state 0 - b.signal.state 0‖ ≤ ε
    rw [a.frozen_state b hi h hθ hs hq,sub_self,norm_zero]
    exact he
  intro s hs'
  change |a.signal.offset s - b.signal.offset s| ≤ ε
  rw [a.offset,b.offset]
  have hu := hv s hs'
  rw [reading_fst] at hu
  exact hu


theorem frozen_output {J : Type*} [Fintype J] {v : UniformInverse.Space J} {α ω : J → A}
    {χ : UniformInverse.Space J → Modal.Mark.Chart ↥A} {s : J → ℝ} {δ : ℝ}
    (slots : Slots i α ω χ s) (hx : x = χ v)
    (hi : i.val = low.val)
    (h : ChartAt low i (labelIndex a.included) (replaceV low (central (Z 0)) 0) x)
    (hθ : |θ| = 1) (hs : 0 ≤ θ*(central (Z 0) low).2)
    (hq : q = reading ν (retained M A) β (Z 0))
    (hρ : ∀ j ∈ A, |byLabel (rate p) j - η j| ≤ ε)
    (hd : ∀ j ∈ A, byLabel (drag p) j ≤ ε)
    (hv : ∀ v ∈ Icc 0 T, |(reading ν (retained M A) β (Z v)).1 - q.1| ≤ ε)
    (hδ : StoppedSignal.outputFactor (ceiling H) T *
      (StoppedSignal.alignFactor (ceiling H) T m * ε) ≤ δ) :
    Weights.Inverse.OutputComparison s v (a.signal.reads ω) (b.signal.reads ω) δ := by
  have hp := StoppedSignal.aligned_close (a := a.signal) (b := b.signal)
    (a.frozen b hi h hθ hs hq hρ hd hv)
  have hb := b.receives slots hx
  have ha : a.signal.receives α v := by
    intro j
    change readSlots α (a.signal.state 0) j = _
    rw [a.frozen_state b hi h hθ hs hq]
    exact hb j
  have hH := a.active.control.one
  have ht := a.active.control.time
  have hF := (StoppedSignal.operatorFactor_nonneg (zero_le_one.trans hH) ht).trans
    (StoppedSignal.outputFactor_ge hH ht)
  exact (hp.observed ha hb slots.same hδ).comparison ((mul_nonneg hF hp.nonneg).trans hδ)

end Kirchhoff.Unified.Arc.PacketFace
