module

public import Unified.PacketArcEnvelope
public import Unified.PacketArcView
public import Unified.PacketArcFeedback

@[expose] public section

/-!
# The two mixed estimates for a pair of actual packet flights

At fixed launch errors and passive centres, the common stiffness
remainder obeys the required feedback inequality. The signed section
data give the corresponding comparison before either flight starts.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc.PacketFace

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Entry packetEntry start)
open Stage.Restore (support)
open scoped Classical

variable {M : ℕ} {A : Finset Label} {D : support M → Param} {r : support M → ℝ}
  {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {H T τ u σ m β s t : ℝ} {i l : A} {p : Packets D r} {Z Y : ℝ → Packets D r}
  (a : PacketFace A H T τ u σ m l ν β p Z t)
  (b : PacketFace A H T τ u σ m l ν β p Y s)
  {z y : support M → Pair} {f : Packets D r} {R : support M → ℝ}

private def outsideSum {J : Type*} [Fintype J] (I : Finset J) (g : J → ℝ) :=
  ∑ j ∈ Iᶜ, g j

private theorem outsideSum_eq {J : Type*} [Fintype J] [DecidableEq J] (I : Finset J) (g : J → ℝ) :
    outsideSum I g = ∑ j ∈ Iᶜ, g j := by
  unfold outsideSum
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_compl]

theorem fixed (hp : dissipative ν p)
    (hR : ∀ j ∉ retained M A, ∀ᵐ q ∂ν j, |(p j q).1| ≤ R j)
    (ha : ∀ j ∈ retained M A, ∀ q, ‖p j q - central p j‖ ≤ 2*tolerance (r j))
    (h0 : Z 0 = assemble z f) (h₀ : Y 0 = assemble y f)
    (hf : f ∈ Candidate.Tube D r) (hP : ∀ j ∉ retained M A, z j = y j) :
    a.signal.remainderBound b.signal
      (offsetRate H T r (∑ j ∈ (retained M A)ᶜ, R j * ‖Y 0 j‖^2)) := by
  intro P hc hx v hv
  rw [a.offset,b.offset,← outsideSum_eq]
  refine a.solves.offset_fixed (A := retained M A) (P := P) (R := R) (z := z) (y := y) (f := f)
    b.solves a.active.control b.active.control hp
    a.rate_bound a.damping hR ha a.initial_bound b.initial_bound h0 h₀ hf hP hc ?_ hv
  intro j hj v hv
  have hu := hx j.val ((mem_retained j).mp hj) v hv
  change Damping.Arcs.amp (byLabel (position Z) j.val v - byLabel (position Y) j.val v)
    (byLabel (Weights.Cluster.velocity Z) j.val v - byLabel (Weights.Cluster.velocity Y) j.val v) ≤ P at hu
  rw [byLabel_apply,byLabel_apply,byLabel_apply,byLabel_apply] at hu
  exact hu


variable {θ E E' δ B ε P : ℝ} {low : support M} {x w : Modal.Mark.Chart ↥A}

theorem fixed_section (hp : dissipative ν p)
    (hR : ∀ j ∉ retained M A, ∀ᵐ q ∂ν j, |(p j q).1| ≤ R j)
    (ha : ∀ j ∈ retained M A, ∀ q, ‖p j q - central p j‖ ≤ 2*tolerance (r j))
    (h0 : Z 0 = sectionInput ν low θ β E' z f)
    (h₀ : Y 0 = sectionInput ν low θ β E' y f)
    (hl : low ∈ retained M A)
    (hf : f ∈ Candidate.Tube D r) (hP : ∀ j ∉ retained M A, z j = y j) :
    a.signal.remainderBound b.signal
      (offsetRate H T r (∑ j ∈ (retained M A)ᶜ, R j * ‖Y 0 j‖^2)) := by
  refine a.fixed b hp hR ha (z := restored ν low θ β E' z f)
    (y := restored ν low θ β E' y f) h0 h₀ hf ?_
  intro j hj
  have hn : j ≠ low := by rintro rfl; exact hj hl
  simp only [restored,replaceV,ite_eq_right hn,hP j hj]

theorem entry (hi : i.val = low.val)
    (uz : ChartAt low i (labelIndex a.included) z x)
    (uy : ChartAt low i (labelIndex b.included) y w)
    (hθ : |θ| = 1) (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < δ) (hD : 0 ≤ P)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ δ^2/2)
    (hx : δ^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hw : δ^2 ≤ Modal.Mark.margin β E 0 0 i w)
    (hd : ∀ j, j ≠ i → ‖x j - w j‖ ≤ P)
    (hp : ∀ j ∉ retained M A, z j = y j)
    (hB : 0 ≤ B) (hz : ∀ j, ‖z j‖ ≤ B) (hy : ∀ j, ‖y j‖ ≤ B)
    (hf : f ∈ Candidate.Tube D r)
    (hroot : rootBudget B E E' (fun j => tolerance (r j)) (retained M A) z ≤ ε)
    (h0 : central (Z 0) = restored ν low θ β E' z f)
    (h₀ : central (Y 0) = restored ν low θ β E' y f) :
    Entry (packetEntry β E δ * ε) (packetEntry β E δ * P)
      (a.signal.state 0) (b.signal.state 0) (start i θ β E x) (start i θ β E w) := by
  rw [a.state,b.state,h0,h₀]
  have hj := labelIndex_section a.included hi
  exact hj.entry uz uy (by simpa using a.active.card) hθ hβ hE hm hD he hsmall hx hw hd
    hp hB hz hy hf (fun j => tolerance_le_one _) hroot

end Kirchhoff.Unified.Arc.PacketFace
