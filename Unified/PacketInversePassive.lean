module

public import Unified.PacketInverse

@[expose] public section

/-!
# Bounds at both ends of a packet band

The argument uses numerical transfer and time differences. In particular,
the central states need not be a solution of a scalar modal system.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Damping.Waits Cascade.Directions Finset
open Weights.Phase (travel)

variable {q : Constants} {a R α μ β γ : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K M l s t : ℕ} {T U : ℕ → Op} {D D' g : ℕ → ℝ} {v : Plane}
    {y : Pair} {x : ℕ → Plane}

theorem past_of_packets
    (h : Schedule a R V S H)
    (hst : s ≤ t) (hp : t ≤ middle S H p (4*(l+K+1)))
    (hu : PastData U D' g v s t q.A q.B q.c q.d μ α (H (l-1)))
    (hl : asPair.symm y ∈ line (travel U s t) v) (hy : x t = asPair.symm y)
    (hx : ∀ i < t, x (i+1) = physical U (exponent a R β γ S H p D') i (x i))
    (hb : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1)
    (hs : ∀ i < t, PacketStep a R V K l (nodeGen S H p i) q.C (q.F * weight a R α V S H p K M i) (D i) (D' i) (T i) (U i)) :
    PastComparison q a R α μ β γ V S H p K M l s t T D v y x := by
  let z := weight a R α V S H p K M
  have hz (i : ℕ) : 0 ≤ z i := (h.weight_pos ..).le
  refine ⟨hp,U,D',g,fun i => q.F*z i,hu,hl,hy,hx,fun i => mul_nonneg q.hF (hz i),
    fun _ _ => le_rfl,?_,?_,?_⟩
  · exact fun i hi => ((hs i hi).time)
  · exact fun i hi hi' => (hs i hi').near (hb i (mem_Ico.mpr ⟨hi,hi'⟩))
  · exact fun i hi => (hs i (hi.trans_le hst)).past

theorem future_of_packets
    (h : Schedule a R V S H)
    (hst : s ≤ t) (ht : t ≤ middle S H p M) (hp : t ≤ middle S H p (4*(l+K+1)))
    (hu : FutureData U D' g v s t (middle S H p M) q.B q.c α (S l))
    (hl : asPair.symm y ∈ line (adjugate (travel U s t)) v) (hy : x s = asPair.symm y)
    (hx : ∀ i ∈ Ico s (middle S H p M),
      x (i+1) = physical U (exponent a R β γ S H p D') i (x i))
    (hb : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1)
    (hs : ∀ i ∈ Ico s (middle S H p M),
      PacketStep a R V K l (nodeGen S H p i) q.C (q.F * weight a R α V S H p K M i) (D i) (D' i) (T i) (U i)) :
    FutureComparison q a R α β γ V S H p K M l s t T D v y x := by
  let z := weight a R α V S H p K M
  have hz (i : ℕ) : 0 ≤ z i := (h.weight_pos ..).le
  refine ⟨hp,U,D',g,fun i => q.F*z i,hu,hl,hy,hx,fun i => mul_nonneg q.hF (hz i),
    fun _ _ => le_rfl,?_,?_,?_⟩
  · exact fun i hi => ((hs i hi).time)
  · intro i hi hi'
    exact (hs i (mem_Ico.mpr ⟨hi,hi'.trans_le ht⟩)).near
      (hb i (mem_Ico.mpr ⟨hi,hi'⟩))
  · intro i hi hi'
    exact (hs i (mem_Ico.mpr ⟨hst.trans hi,hi'⟩)).future

end Kirchhoff.Unified.Stage.Passive


namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.Directions Weights.Phase Finset
open Damping.Transfer.Modal (Trace)
open Damping.Waits (nodeGen)

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {q : Passive.Constants} {V : ℕ → ℝ} {a R α μ : ℝ}
    {e : ℕ → ℕ} {F G : Trace Label} {A U : Label → ℕ → Op} {r : HalfStay.Route}

def PacketChanges (q : Passive.Constants) (a R α : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (F G : Trace Label) (A U : Label → ℕ → Op) : Prop :=
  ∀ i ∈ support M, ∀ j < c.center M,
    Passive.PacketStep a R V K i.1 (nodeGen c.short c.long c.out j) q.C
      (q.F * c.trialWeight a R α V K j) (F.duration j) (G.duration j) (A i j) (U i j)

theorem prepares_of_packets
    (u : Passive.PacketData q α μ c.short c.long e K (M+1) A F.duration r)
    (hK : 1 ≤ K)
    (hclock : ∀ i ∈ support (M+1), Passive.LabelClock a R α F.base (F.friction (F.frequency i))
      V c.short c.long c.out K W i.1 q.d)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (b : c.Slot) {B : Op} {v : Plane} {y₀ : Pair} {z : b.Local c.N → Pair}
    (hb : c.Reading e K A r b B v) (hx : c.Compared q a R α μ V e K F A b v y₀ z) :
    c.Prepares q a R α μ V K W b (A (c.slotLabel b)) (c.slotExponent a R F b) B v y₀ z := by
  have hi : introEdge (c.slotLabel b) < M+1 := mem_support.mp (c.slotLabel_mem b)
  have hclock := hclock _ (c.slotLabel_mem b)
  cases hs : b.future with
  | false =>
    have hl : 1 ≤ (c.slotLabel b).1 := by rw [(c.slotLabel_intro b hs).1]; omega
    obtain ⟨hp,hB⟩ := hb.past hs
    have ht := u.past _ hi hl _ hb.unit hp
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
    have ht := u.future _ hi hl _ hb.unit hp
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

private theorem packet_before {i : Label} (hi : i.1+K+3 ≤ M/4) :
    introEdge i < M ∧ removeEdge i+1 ≤ M ∧
    introEdge i ≤ 4*(i.1+K+1) ∧ 4*(i.1+K+1) ≤ M := by
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [introEdge,removeEdge] at * <;> omega

theorem compared_of_packets
    (u : Passive.PacketData q α μ c.short c.long e K M U G.duration r)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (h : Schedule a R V c.short c.long) (hK : 1 ≤ K)
    (b : c.Slot) {B : Op} {v : Plane} {y₀ : Pair} {z : b.Local c.N → Pair}
    (hb : c.Reading e K A r b B v)
    (hmodel : (c.slotLabel b).1+K+3 ≤ M/4 → c.OldEquations a R e K F G U b v y₀ z)
    (harc : (c.slotLabel b).1+K+3 ≤ M/4 → c.PacketChanges q a R α V K F G A U)
    (hnew : b.future = true → (c.slotLabel b).1+K+3 ≤ M/4 →
      Passive.NewComparison q a R α μ V c.short c.long c.out K M (c.slotLabel b).1 c.N
        (A (c.slotLabel b)) (c.slotExponent a R F b) (b.model z)) :
    c.Compared q a R α μ V e K F A b v y₀ z := by
  unfold Compared
  dsimp only
  intro hold
  obtain ⟨hi,hl,hi',hl'⟩ := packet_before hold
  have hc := hmodel hold
  have hd := harc hold _ (mem_support.mpr hi)
  cases hs : b.future with
  | false =>
    simp only [OldEquations,hs,Bool.false_eq_true,↓reduceIte] at hc ⊢
    have hp := u.past _ hi (by rw [(c.slotLabel_intro b hs).1]; omega) _ hb.unit (hb.past hs).1
    have heq := c.past_inner_eq he b hs
    have hst := past_order c.short c.long e hK (c.slotLabel b)
    have hbnd := past_generation c.short c.long e K (c.slotLabel b)
    rw [← heq] at hst hbnd
    rw [← he] at hbnd
    have hu := hp
    rw [← heq] at hu
    have ht : b.inner ≤ c.center (4*((c.slotLabel b).1+K+1)) := by
      rw [c.past_inner b hs]
      exact c.strict.monotone hi'
    exact Passive.past_of_packets h hst ht hu hc.2.1 hc.1 hc.2.2 hbnd
      (fun j hj => hd j (hj.trans_le (ht.trans (c.strict.monotone hl'))))
  | true =>
    simp only [OldEquations,hs,↓reduceIte] at hc ⊢
    have heq := c.future_inner_eq he b hs
    have hf : futureStop c.short c.long e K (M+1) (c.slotLabel b) =
        futureStop c.short c.long e K M (c.slotLabel b) := by
      rw [futureStop,futureStop,endMark,endMark,min_eq_left hl',min_eq_left (hl'.trans (Nat.le_succ _))]
    rw [hf]
    refine ⟨?_,hnew hs hold⟩
    have hu := u.future _ hi hl _ hb.unit (hb.future hs).1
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
    refine Passive.future_of_packets h hst hbound ht.le hu hc.2.1 hc.1 hc.2.2 ?_
      (fun j hj => hd j (mem_Ico.mp hj).2)
    intro j hj
    have hk := (mem_Ico.mp hj).1
    rw [c.future_inner b hs] at hk
    have hn := Damping.Waits.nodeGen_mono c.short c.long c.out hk
    rw [Damping.Waits.nodeGen_middle,removal_gen] at hn
    omega

end Kirchhoff.Unified.Stage.Restore.Clock
