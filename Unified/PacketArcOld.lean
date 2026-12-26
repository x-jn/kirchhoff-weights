module

public import Unified.PacketArcReturn
public import Unified.PacketArcView

@[expose] public section

/-!
# Two comparisons on an old edge

The physical output uses the larger support. To split the error, the
auxiliary flight uses the old support and energy but the new active
input. The old comparison is therefore on a single spectral space.
The second comparison involves two possibly different supports.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Set MeasureTheory Cascade Weights.Cluster
open Weights.Inverse (Observed OutputComparison Mixed Transfer)
open Cascade.UniformInverse (Space)
open Stage.Restore (support)
open scoped Classical

variable {M N : ℕ} {A : Finset Label}
    {D : support M → Param} {r : support M → ℝ}
    {D' : support N → Param} {r' : support N → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {ν' : ∀ j, Measure (Band (D' j) (r' j))} [∀ j, IsProbabilityMeasure (ν' j)]
    {H T τ u σ m β s t P : ℝ} {l : A} {p : Packets D r} {p' : Packets D' r'}
    {Z : ℝ → Packets D r} {Y : ℝ → Packets D' r'}

theorem PacketFace.close
    (a : PacketFace A H T τ u σ m l ν β p Z t)
    (b : PacketFace A H T τ u σ m l ν' β p' Y s)
    (hρ : ∀ j : A, rate p (labelIndex a.included j) = rate p' (labelIndex b.included j))
    (hd : ∀ j : A, drag p (labelIndex a.included j) = drag p' (labelIndex b.included j))
    (hU : ∀ j : A, ‖central (Z 0) (labelIndex a.included j) -
      central (Y 0) (labelIndex b.included j)‖ ≤ P)
    (hT : ∀ v ∈ Icc 0 T, |t-s| + |rigidity ν β Z v - rigidity ν' β Y v| ≤ P) :
    a.signal.Close b.signal P := by
  have hd' := (le_add_of_nonneg_right (abs_nonneg _)).trans (hT t a.hit.mem)
  have hP := (abs_nonneg _).trans hd'
  refine ⟨hP,?_,?_,?_,fun v hv => (le_add_of_nonneg_left (abs_nonneg _)).trans (hT v hv),hd'⟩
  · intro j hj
    let k : A := ⟨j,hj⟩
    rw [show byLabel (rate p) j = _ from byLabel_apply (rate p) (labelIndex a.included k),
      show byLabel (rate p') j = _ from byLabel_apply (rate p') (labelIndex b.included k),
      hρ k,sub_self,abs_zero]
    exact hP

  · intro j hj
    let k : A := ⟨j,hj⟩
    rw [show byLabel (drag p) j = _ from byLabel_apply (drag p) (labelIndex a.included k),
      show byLabel (drag p') j = _ from byLabel_apply (drag p') (labelIndex b.included k),
      hd k,sub_self,abs_zero]
    exact hP
  intro j hj
  let k : A := ⟨j,hj⟩
  change ‖((a.signal.state 0).1 k,(a.signal.state 0).2 k) -
    ((b.signal.state 0).1 k,(b.signal.state 0).2 k)‖ ≤ P
  rw [a.state,b.state]
  exact hU k

namespace StoppedSignal

variable {ι J : Type*} [Fintype J] {L : Finset ι} {k : L}
    {ρ d η ρ' d' : ι → ℝ}
    {a b : StoppedSignal L H T τ u σ m k ρ d}
    {c q : StoppedSignal L H T τ u σ m k η 0}
    {g : StoppedSignal L H T τ u σ m k ρ' d'}
    {α ω : J → L} {w : J → ℝ}
    {ε δ D B : ℝ} {x y X G : Space J} {F : Space J → Space J} {U : J → Space J → Transfer}

theorem FourSignals.old (p : FourSignals a b c q ε D)
    (h : g.Close a P)
    (hs : signalLimit H T m * ε ≤ m/2)
    (hc : signalRate H T m * ε * D ≤ δ * ‖y-x‖)
    (he : operatorFactor H T * (alignFactor H T m * ε) ≤ δ)
    (hB : outputFactor H T * P ≤ B)
    (hx : b.receives α x) (hy : a.receives α y) (hg : g.receives α y)
    (hi : ∀ j, w j < 1 → α j = ω j)
    (hX : X = b.reads ω) (hG : G = g.reads ω)
    (hF : F x = q.reads ω) (hF' : F y = c.reads ω)
    (hU : ∀ j, w j < 1 → U j x = q.matrix (α j))
    (hU' : ∀ j, w j < 1 → U j y = c.matrix (α j)) :
    ∃ (f : Space J → Space J) (r : ℝ), r ≤ δ ∧ f x = X ∧
      OutputComparison w y G (f y) B ∧ Mixed F U w f x y r := by
  obtain ⟨f,hf,hf',hm⟩ := (p.observed hs hc he hx hy hi hF hF' hU hU').mixed
  have hH := a.control.one
  have hT := a.control.time
  have hz := (operatorFactor_nonneg (zero_le_one.trans hH) hT).trans (outputFactor_ge hH hT)
  refine ⟨f,δ,le_rfl,hf.trans hX.symm,?_,hm⟩
  rw [hf',hG]
  exact (h.observed hg hy hi hB).comparison ((mul_nonneg hz h.nonneg).trans hB)

end StoppedSignal
end Kirchhoff.Unified.Arc
