module

public import Unified.PacketArcRoot
public import Unified.PacketArcOffset
public import Unified.PacketArcStop
public import Weights.ClusterTrim

@[expose] public section

/-!
# Reading a scalar stopped signal from a packet trajectory

The active labels and the indices of integration are connected by
the inclusion into the finite support. All modal pairs are evaluated
at the marked spectral points. The stiffness remains the integral
over the entire support.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Set MeasureTheory Cascade Weights.Cluster
open Damping.Arcs (Active Hit)
open Stage.Restore (support)
open scoped Classical

variable {M : ℕ} {A : Finset Label}

def labelIndex (hA : A ⊆ support M) (j : A) : support M :=
  ⟨j.val,hA j.property⟩

theorem labelIndex_section (hA : A ⊆ support M) {low : support M} {i : A}
    (hi : i.val = low.val) :
    SectionIndex (retained M A) low i (labelIndex hA) := by
  refine ⟨fun _ _ h => Subtype.ext (congrArg (fun j : support M => j.val) h),fun j =>
    (mem_retained _).mpr j.property,?_,Subtype.ext hi⟩
  exact fun j hj => ⟨⟨j.val,(mem_retained _).mp hj⟩,rfl⟩

variable {D : support M → Param} {r : support M → ℝ}

structure PacketFace (A : Finset Label) (H T τ u σ m : ℝ) (l : A)
    (ν : ∀ j, Measure (Band (D j) (r j))) [∀ j, IsProbabilityMeasure (ν j)]
    (β : ℝ) (p : Packets D r) (Z : ℝ → Packets D r) (t : ℝ) : Prop where
  included : A ⊆ support M
  solves : OnArc ν β p Z (Icc 0 T)
  active : Active A H T (byLabel (rate p)) (byLabel (drag p))
    (rigidity ν β Z) (byLabel (position Z)) (byLabel (Weights.Cluster.velocity Z))
  hit : Hit T τ u σ m (byLabel (rate p) l.val)
    (byLabel (position Z) l.val) (byLabel (Weights.Cluster.velocity Z) l.val) t
  positive : ∀ j ∈ A, 0 < byLabel (rate p) j

namespace PacketFace

variable {H T τ u σ m β t : ℝ} {l : A} {p : Packets D r} {Z : ℝ → Packets D r}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    (a : PacketFace A H T τ u σ m l ν β p Z t)

def signal :
    StoppedSignal A H T τ u σ m l (byLabel (rate p)) (byLabel (drag p)) where
  x := byLabel (position Z)
  v := byLabel (Weights.Cluster.velocity Z)
  c := rigidity ν β Z
  finish := t
  active := a.active
  hit := a.hit
  vanishes := fun j hj he => False.elim ((a.positive j hj).ne' he)

theorem offset (v : ℝ) : a.signal.offset v = packetOffset ν β (retained M A) Z v := by
  change rigidity ν β Z v - Damping.Arcs.mass A (byLabel (position Z)) v = _
  rw [mass_labels a.included]
  rfl

theorem state (v : ℝ) :
    a.signal.state v = projected (labelIndex a.included) (central (Z v)) := by
  apply Prod.ext <;> funext j
  · exact congrFun (byLabel_apply (position Z) (labelIndex a.included j)) v
  exact congrFun (byLabel_apply (Weights.Cluster.velocity Z) (labelIndex a.included j)) v


include a in
theorem rate_bound (j : support M) (hj : j ∈ retained M A) : |(central p j).1| ≤ H := by
  simpa only [byLabel_apply,rate] using a.active.freq j.val ((mem_retained j).mp hj)

include a in
theorem damping (j : support M) (hj : j ∈ retained M A) : 0 ≤ (central p j).2 := by
  have h : 0 ≤ (central p j).2 / 2 := by
    simpa only [byLabel_apply,drag] using a.active.damp j.val ((mem_retained j).mp hj)
  linarith only [h]

include a in
theorem initial_bound (j : support M) (hj : j ∈ retained M A) : ‖central (Z 0) j‖ ≤ H := by
  simpa only [byLabel_apply,position,Weights.Cluster.velocity,Damping.Arcs.amp,Prod.mk.eta] using
    a.active.initial j.val ((mem_retained j).mp hj)

variable {J : Type*} {α ω : J → A}

theorem reads (ω : J → A) (j : J) :
    a.signal.reads ω j = central (Z t) (labelIndex a.included (ω j)) := by
  rw [StoppedSignal.reads,a.state]
  rfl

variable [Fintype J] {i : A} {χ : Cascade.UniformInverse.Space J → Modal.Mark.Chart ↥A}
  {s : J → ℝ} {x : Cascade.UniformInverse.Space J}
  {low : support M} {z : support M → Pair} {f : Packets D r} {θ E : ℝ}

theorem receives (hs : Slots i α ω χ s) (hi : i.val = low.val)
    (hz : ChartAt low i (labelIndex a.included) z (χ x))
    (h0 : central (Z 0) = restored ν low θ β E z f) : a.signal.receives α x := by
  intro j
  have hindex := labelIndex_section a.included hi
  have hn : labelIndex a.included (α j) ≠ low := by
    rw [← hindex.marked]
    exact fun he => hs.other j (hindex.injective he)
  change readSlots α (a.signal.state 0) j = x j
  rw [a.state,h0]
  change restored ν low θ β E z f (labelIndex a.included (α j)) = _
  simp only [restored,replaceV,ite_eq_right hn,hz.read _ (hs.other j),hs.pad,Prod.mk.eta]

end PacketFace
end Kirchhoff.Unified.Arc
