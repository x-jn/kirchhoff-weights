module

public import Unified.StageBands
public import Unified.StagePassiveBox

@[expose] public section

/-!
# From the physical bands to a passive slot

The middle index is the same in the physical and phase descriptions.
The true transfer path is supplied by a single prepared trial.
Comparison with the model is needed only for labels outside the last
K+3 generations.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Weights.Phase
open Damping.Transfer.Modal (Trace)
open Finset

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ : ℝ}
    {e : ℕ → ℕ} {F : Trace Label} {A : Label → ℕ → Op} {r : HalfStay.Route}

def slotExponent (a R : ℝ) (F : Trace Label) (b : c.Slot) :=
  exponent a R F.base (F.friction (F.frequency (c.slotLabel b)))
    c.short c.long c.out F.duration

theorem past_inner_eq (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (b : c.Slot) (hb : b.future = false) :
    b.inner = pastStop c.short c.long e (c.slotLabel b) := by
  rw [c.slot_inner,hb,pastStop,(c.slotLabel_intro b hb).2,center,he]
  rfl

theorem future_inner_eq (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (b : c.Slot) (hb : b.future = true) :
    b.inner = futureStart c.short c.long e (c.slotLabel b) := by
  rw [c.slot_inner,hb,futureStart,(c.slotLabel_remove b hb).2,center,he]
  rfl

structure Reading (e : ℕ → ℕ) (K : ℕ) (A : Label → ℕ → Op) (r : HalfStay.Route)
    (b : c.Slot) (B : Op) (v : Plane) : Prop where
  unit : ‖v‖ = 1
  past : b.future = false →
    HalfStay.Endpoint (r.U (c.slotLabel b) (introEdge (c.slotLabel b))) .past v ∧
    B = travel (A (c.slotLabel b)) (pastStart c.short c.long e K (c.slotLabel b))
      (pastStop c.short c.long e (c.slotLabel b))
  future : b.future = true →
    HalfStay.Endpoint (r.U (c.slotLabel b) (removeEdge (c.slotLabel b)+1)) .future v ∧
    B = adjugate (travel (A (c.slotLabel b)) (futureStart c.short c.long e (c.slotLabel b))
      (futureStop c.short c.long e K (M+1) (c.slotLabel b)))

def Compared (q : Passive.Constants) (a R α μ : ℝ) (V : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ)
    (F : Trace Label) (A : Label → ℕ → Op) (b : c.Slot) (v : Plane)
    (y₀ : Pair) (z : b.Local c.N → Pair) : Prop :=
  let i := c.slotLabel b
  let γ := F.friction (F.frequency i)
  let x := b.model z
  i.1+K+3 ≤ M/4 →
    if b.future then
      Passive.FutureComparison q a R α F.base γ V c.short c.long c.out K M i.1 b.inner
        (futureStop c.short c.long e K (M+1) i) (A i) F.duration v y₀ x ∧
      Passive.NewComparison q a R α μ V c.short c.long c.out K M i.1 c.N (A i)
        (c.slotExponent a R F b) x
    else
      Passive.PastComparison q a R α μ F.base γ V c.short c.long c.out K M i.1
        (pastStart c.short c.long e K i) b.inner (A i) F.duration v y₀ x

theorem prepares_of_trial
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F A r)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (b : c.Slot) {B : Op} {v : Plane} {y₀ : Pair} {z : b.Local c.N → Pair}
    (hb : c.Reading e K A r b B v) (hx : c.Compared q a R α μ V e K F A b v y₀ z) :
    c.Prepares q a R α μ V K W b (A (c.slotLabel b)) (c.slotExponent a R F b) B v y₀ z := by
  have hi : introEdge (c.slotLabel b) < M+1 := mem_support.mp (c.slotLabel_mem b)
  have hclock := u.clock hi
  rw [← he] at hclock
  cases hs : b.future with
  | false =>
    have hl : 1 ≤ (c.slotLabel b).1 := by rw [(c.slotLabel_intro b hs).1]; omega
    have hK : 1 ≤ K := by have := u.width.large; omega
    obtain ⟨hp,hB⟩ := hb.past hs
    have ht := (u.past hi hl hb.unit hp).1
    refine ⟨F.base,F.friction (F.frequency (c.slotLabel b)),F.duration,
      pastDivisors r c.short c.long e K A (c.slotLabel b),
      pastStart c.short c.long e K (c.slotLabel b),hclock,rfl,?_⟩
    simp only [Compared,hs,Bool.false_eq_true,↓reduceIte] at hx ⊢
    refine ⟨?_,?_,?_,?_,hx⟩
    · rw [c.past_inner_eq he b hs]
      exact past_order _ _ _ hK _
    · rw [c.past_inner_eq he b hs]
      exact hB
    · rw [c.past_inner_eq he b hs]
      exact ht
    · rw [c.past_inner_eq he b hs,he]
      exact past_generation _ _ _ _ _
  | true =>
    have hl : removeEdge (c.slotLabel b)+1 ≤ M+1 := by
      rw [(c.slotLabel_remove b hs).2]
      exact b.edge.isLt
    obtain ⟨hp,hB⟩ := hb.future hs
    have ht := u.future hi hl hb.unit hp
    refine ⟨F.base,F.friction (F.frequency (c.slotLabel b)),F.duration,
      futureDivisors r c.short c.long e K (M+1) A (c.slotLabel b),
      futureStop c.short c.long e K (M+1) (c.slotLabel b),hclock,rfl,?_⟩
    simp only [Compared,hs,↓reduceIte] at hx ⊢
    refine ⟨?_,?_,?_,fun h => (hx h).1,fun h => (hx h).2⟩
    · rw [c.future_inner_eq he b hs]
      exact future_order _ _ _ _ hl
    · rw [c.future_inner_eq he b hs]
      exact hB
    · rw [c.future_inner_eq he b hs,N,center,he]
      exact ht

end Kirchhoff.Unified.Stage.Restore.Clock
