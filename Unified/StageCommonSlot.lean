module

public import Unified.StagePrepared
public import Unified.StagePassiveCompare

@[expose] public section

/-!
# Comparison with the actual solved prefix

For a label outside the last K+3 generations the two future products
have exactly the same outer endpoint. The previous trajectory therefore
supplies the line and the old forward steps with no terminal correction.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Weights.Phase Finset
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ L J E : ℝ}
    {e : ℕ → ℕ} {F G : Trace Label} {A U : Label → ℕ → Op} {r : HalfStay.Route}

def OldEquations (a R : ℝ) (e : ℕ → ℕ) (K : ℕ)
    (F G : Trace Label) (U : Label → ℕ → Op) (b : c.Slot) (v : Plane)
    (y₀ : Pair) (z : b.Local c.N → Pair) : Prop :=
  let i := c.slotLabel b
  let x := b.model z
  let d := exponent a R F.base (F.friction (F.frequency i)) c.short c.long c.out G.duration
  x b.inner = asPair.symm y₀ ∧
    if b.future then
      asPair.symm y₀ ∈ line
        (adjugate (travel (U i) b.inner (futureStop c.short c.long e K M i))) v ∧
      ∀ j ∈ Ico b.inner (c.center M), x (j+1) = Passive.physical (U i) d j (x j)
    else
      asPair.symm y₀ ∈ line (travel (U i) (pastStart c.short c.long e K i) b.inner) v ∧
      ∀ j < b.inner, x (j+1) = Passive.physical (U i) d j (x j)

def OldArcs (a R α L J E : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (F G : Trace Label) (A U : Label → ℕ → Op) (b : c.Slot) : Prop :=
  let i := c.slotLabel b
  ∀ j < c.center M,
    Passive.OldStep a R α F.base (F.friction (F.frequency i)) (F.frequency i) L J E
      (c.trialWeight a R α V K j) c.short i.1 (Damping.Waits.nodeGen c.short c.long c.out j)
      (F.duration j) (G.duration j) (A i j) (U i j)

private theorem far_before {i : Label} (hi : i.1+K+3 ≤ M/4) :
    introEdge i < M ∧ removeEdge i+1 ≤ M ∧
    introEdge i ≤ 4*(i.1+K+1) ∧ 4*(i.1+K+1) ≤ M := by
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [introEdge,removeEdge] at * <;> omega

theorem compared_of_old
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W M G U r)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (hm : Loss.Moments a R α L c.short) (hg : Passive.Gains a L q.F q.C J E K)
    (b : c.Slot) {B : Op} {v : Plane} {y₀ : Pair} {z : b.Local c.N → Pair}
    (hb : c.Reading e K A r b B v)
    (hmodel : (c.slotLabel b).1+K+3 ≤ M/4 → c.OldEquations a R e K F G U b v y₀ z)
    (harc : (c.slotLabel b).1+K+3 ≤ M/4 → c.OldArcs a R α L J E V K F G A U b)
    (hnew : b.future = true → (c.slotLabel b).1+K+3 ≤ M/4 →
      Passive.NewComparison q a R α μ V c.short c.long c.out K M (c.slotLabel b).1 c.N
        (A (c.slotLabel b)) (c.slotExponent a R F b) (b.model z)) :
    c.Compared q a R α μ V e K F A b v y₀ z := by
  unfold Compared
  dsimp only
  intro hold
  obtain ⟨hi,hl,hi',hl'⟩ := far_before hold
  have h := u.uniform.damping.toReady.toSchedule
  have hc := hmodel hold
  have hd := harc hold
  cases hs : b.future with
  | false =>
    simp only [OldEquations,hs,Bool.false_eq_true,↓reduceIte] at hc ⊢
    have hp := u.past hi (by rw [(c.slotLabel_intro b hs).1]; omega) hb.unit (hb.past hs).1
    have heq := c.past_inner_eq he b hs
    have hK : 1 ≤ K := by have := u.width.large; omega
    have hst := past_order c.short c.long e hK (c.slotLabel b)
    have hbnd := past_generation c.short c.long e K (c.slotLabel b)
    rw [← heq] at hst hbnd
    rw [← he] at hbnd
    have hu := hp.1
    rw [← heq] at hu
    have ht : b.inner ≤ c.center (4*((c.slotLabel b).1+K+1)) := by
      rw [c.past_inner b hs]
      exact c.strict.monotone hi'
    exact Passive.past_of_arcs h hm hg hst ht hu hc.2.1 hc.1 hc.2.2 hbnd
      (fun j hj => hd j (hj.trans_le (ht.trans (c.strict.monotone hl'))))
  | true =>
    simp only [OldEquations,hs,↓reduceIte] at hc ⊢
    have heq := c.future_inner_eq he b hs
    have hf : futureStop c.short c.long e K (M+1) (c.slotLabel b) =
        futureStop c.short c.long e K M (c.slotLabel b) := by
      rw [futureStop,futureStop,endMark,endMark,min_eq_left hl',min_eq_left (hl'.trans (Nat.le_succ _))]
    rw [hf]
    refine ⟨?_,hnew hs hold⟩
    have hu := u.future hi hl hb.unit (hb.future hs).1
    have hst := future_order c.short c.long e K hl
    rw [← heq] at hst hu
    have ht : futureStop c.short c.long e K M (c.slotLabel b) =
        c.center (4*((c.slotLabel b).1+K+1)) := by
      rw [futureStop,endMark,min_eq_left hl',center,he]
      rfl
    have hbound := ht.le.trans (c.strict.monotone hl')
    have h0 : Weights.Phase.middle c.short c.long e M = c.center M := by
      rw [center,he]
      rfl
    rw [h0] at hu
    refine Passive.future_of_arcs h hm hg hst hbound ht.le hu hc.2.1 hc.1 hc.2.2 ?_
      (fun j hj => hd j (mem_Ico.mp hj).2)
    intro j hj
    have hk := (mem_Ico.mp hj).1
    rw [c.future_inner b hs] at hk
    have hn := Damping.Waits.nodeGen_mono c.short c.long c.out hk
    rw [Damping.Waits.nodeGen_middle,removal_gen] at hn
    omega

end Kirchhoff.Unified.Stage.Restore.Clock
