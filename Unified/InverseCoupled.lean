module

public import Unified.InverseSlots
public import Weights.InverseBox

@[expose] public section

/-!
# A fixed point of the simultaneous active, passive and energy updates

The reduced transfers and the damping exponents are evaluated at the
same input that determines the stopped active maps. Only the active
output enters the coefficient at each inner endpoint. The propagation
used here includes the scalar damping factor on each individual step.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage

open Weights.Inverse
open Cascade.UniformInverse (Layout Operator)
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.Directions (asPair Op)
open Kirchhoff.Unified.Stage.Passive (Slot)

variable {K : Type} {S : K → Type} [∀ k, Fintype (S k)] {M N : ℕ}
    {m : Layout K (Fin M)} {I : ∀ k, S k}

/-- The energy indices are chronological and the passive indices
include each anchor. -/
abbrev SwitchBox (m : Layout K (Fin M)) (I : ∀ k, S k) (N : ℕ) :=
  TrialBox m I (fun i : Slot m I => i.Local N) N

namespace SwitchBox

variable (b : SwitchBox m I N)

def Anchored : Prop :=
  (∀ i : Slot m I, b.active i = i.active) ∧
  (∀ i : Slot m I, b.bound i = i.bound N)

variable {P Q : Periods S} {κ : ℝ}
    {A : ∀ k, ℤ → Operator (S k)}
    {T : b.box → Bands m S} {X G Y : b.box → m.States S}
    {F : b.box → Slot m I → ℕ → Op} {d : b.box → Slot m I → ℕ → ℝ}
    {Enew : b.box → Energy N} {loss : b.box → ℕ → ℝ}

/-- All three coordinate equations, including the exact normalization
of the passive solutions at each inner end. -/
def Solves (P Q : Periods S) (G X : b.box → m.States S) (T : b.box → Bands m S)
    (F : b.box → Slot m I → ℕ → Op) (d : b.box → Slot m I → ℕ → ℝ)
    (loss : b.box → ℕ → ℝ) (t : b.box) : Prop :=
  Orbit m (G t) t.val.1 ∧ Joined m I t.val.1 ∧
  OnLines m I P Q (T t) (X t) t.val.1 ∧
  (∀ i : Slot m I, i.active t.val.1 = t.val.2.1 i (i.bound N)) ∧
  (∀ i : Slot m I, ∀ u : i.Local N, t.val.2.1 i u =
    i.output P Q (T t) t.val.1 (F t i) (d t i) u) ∧
  (∀ i : Slot m I, ∀ u v : i.Local N, i.index v = i.index u + 1 →
    t.val.2.1 i v =
      asPair (Passive.physical (F t i) (d t i) (i.index u) (asPair.symm (t.val.2.1 i u)))) ∧
  t.val.2.2 0 = b.E ∧
  ∀ n : Fin N, t.val.2.2 n.succ = t.val.2.2 n.castSucc - loss t n.val

/-- The two bounds required for propagation depend only on the
individual passive output, so they can be estimated one slot at a time. -/
def Caps (P Q : Periods S) (T : b.box → Bands m S) (X : b.box → m.States S)
    (F : b.box → Slot m I → ℕ → Op) (d : b.box → Slot m I → ℕ → ℝ) : Prop :=
  ∀ (t : b.box) (y : m.States S), OnLines m I P Q (T t) (X t) y →
    NodeBound m I b.α b.w (y-b.Y₀) b.radius →
    ∀ i : Slot m I, ∀ u : i.Local N,
      ‖i.output P Q (T t) y (F t i) (d t i) u‖ ≤ b.rad i u ∧
      ‖i.output P Q (T t) y (F t i) (d t i) u - b.Z₀ i u‖ ≤ b.step i u

theorem fixed (hanchor : b.Anchored) (hne : b.box.Nonempty)
    (hl : ∀ k j, Block (P k j)) (hr : ∀ k j, Block (Q k j))
    (ht : Continuous T) (hc : ∀ t, BandsClose m P Q (T t) κ)
    (hy : Continuous Y)
    (hshot : ∀ t, Update m A t.val.1 (G t) (Y t) ∧ Joined m I (Y t) ∧
      OnLines m I P Q (T t) (X t) (Y t) ∧ NodeBound m I b.α b.w (Y t-b.Y₀) b.radius)
    (hF : ∀ i s, Continuous (fun t => F t i s))
    (hd : ∀ i s, Continuous (fun t => d t i s))
    (hdet : ∀ t i s, (F t i s).det = 1)
    (hp : b.Caps P Q T X F d)
    (he : Continuous Enew) (heb : ∀ t, b.EnergyBounds (Enew t))
    (hel : ∀ t (n : Fin N), Enew t n.succ = Enew t n.castSucc - loss t n.val) :
    ∃ t, b.Solves P Q G X T F d loss t := by
  let Z := fun t : b.box => fun i : Slot m I =>
    (i.output P Q (T t) (Y t) (F t i) (d t i) : i.Local N → Cascade.Directions.Pair)
  have hz : Continuous Z := by
    apply continuous_pi
    intro i
    exact i.continuous_output (hF i) (hd i) ht hy hc hl hr N
  have hpass (t : b.box) : b.PassiveBounds (Y t) (Z t) := by
    obtain ⟨_,_,hline,hbound⟩ := hshot t
    have h := hp t (Y t) hline hbound
    refine ⟨fun i u => (h i u).1, fun i u => (h i u).2, fun i => ?_⟩
    rw [hanchor.1 i,hanchor.2 i]
    exact i.endpoint hline (hc t) hl hr (F t i) (d t i) N

  obtain ⟨t,h₁,h₂,h₃⟩ := b.fixed_point hne hy hz he
    (fun t => (hshot t).2.2.2) (fun t => (hshot t).2.1) hpass heb
  obtain ⟨hup,hj,hline,_⟩ := hshot t
  rw [h₁] at hup hj hline
  refine ⟨t,(update_fixed m A _ _).mp hup,hj,hline,?_,?_,?_,t.property.2.2.2.2,?_⟩
  · intro i
    have h := t.property.2.2.1.2.2 i
    rwa [hanchor.1 i,hanchor.2 i] at h
  · intro i u
    rw [← h₁,← h₂]
  · intro i u v huv
    rw [← h₂]
    exact i.step (hdet t i) (d t i) P Q (T t) (Y t) huv
  · intro n
    rw [← h₃]
    exact hel t n

end SwitchBox
end Kirchhoff.Unified.Stage
