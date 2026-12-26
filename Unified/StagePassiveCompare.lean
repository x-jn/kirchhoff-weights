module

public import Unified.StagePassiveArc
public import Unified.StagePassiveFuture

@[expose] public section

/-!
# Passive comparison on the common prefix

The input at a given clock value is a genuine pair of old stopped
arcs. Both orientations use that same comparison and the same
choice of the sequence Δ, including the terminal step.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Damping.Waits Cascade.Directions Finset
open Weights.Phase (travel)

variable {q : Constants} {a R α μ β γ ω L J E : ℝ} {V S H : ℕ → ℝ} {p : ℕ → ℕ}
    {K M l s t : ℕ} {T U : ℕ → Op} {D D' g : ℕ → ℝ} {v : Plane}
    {y : Pair} {x : ℕ → Plane}

theorem past_of_arcs
    (h : Schedule a R V S H) (hm : Loss.Moments a R α L S) (hg : Gains a L q.F q.C J E K)
    (hst : s ≤ t) (hp : t ≤ middle S H p (4*(l+K+1)))
    (hu : PastData U D' g v s t q.A q.B q.c q.d μ α (H (l-1)))
    (hl : asPair.symm y ∈ line (travel U s t) v) (hy : x t = asPair.symm y)
    (hx : ∀ i < t, x (i+1) = physical U (exponent a R β γ S H p D') i (x i))
    (hb : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1)
    (hs : ∀ i < t, OldStep a R α β γ ω L J E (weight a R α V S H p K M i)
      S l (nodeGen S H p i) (D i) (D' i) (T i) (U i)) :
    PastComparison q a R α μ β γ V S H p K M l s t T D v y x := by
  let z := weight a R α V S H p K M
  have hz (i : ℕ) : 0 ≤ z i := (h.weight_pos ..).le
  refine ⟨hp,U,D',g,fun i => q.F*z i,hu,hl,hy,hx,fun i => mul_nonneg q.hF (hz i),
    fun _ _ => le_rfl,?_,?_,?_⟩
  · exact fun i hi => ((hs i hi).estimate h hm hg (hz i) q.hF).1
  · exact fun i hi hi' => (hs i hi').near h hm hg (hz i) q.hF (hb i (mem_Ico.mpr ⟨hi,hi'⟩))
  · exact fun i hi => (hs i (hi.trans_le hst)).past h hm hg (hz i) q.hF

theorem future_of_arcs
    (h : Schedule a R V S H) (hm : Loss.Moments a R α L S) (hg : Gains a L q.F q.C J E K)
    (hst : s ≤ t) (ht : t ≤ middle S H p M) (hp : t ≤ middle S H p (4*(l+K+1)))
    (hu : FutureData U D' g v s t (middle S H p M) q.B q.c α (S l))
    (hl : asPair.symm y ∈ line (adjugate (travel U s t)) v) (hy : x s = asPair.symm y)
    (hx : ∀ i ∈ Ico s (middle S H p M),
      x (i+1) = physical U (exponent a R β γ S H p D') i (x i))
    (hb : ∀ i ∈ Ico s t, l ≤ nodeGen S H p i + K + 1)
    (hs : ∀ i ∈ Ico s (middle S H p M),
      OldStep a R α β γ ω L J E (weight a R α V S H p K M i)
        S l (nodeGen S H p i) (D i) (D' i) (T i) (U i)) :
    FutureComparison q a R α β γ V S H p K M l s t T D v y x := by
  let z := weight a R α V S H p K M
  have hz (i : ℕ) : 0 ≤ z i := (h.weight_pos ..).le
  refine ⟨hp,U,D',g,fun i => q.F*z i,hu,hl,hy,hx,fun i => mul_nonneg q.hF (hz i),
    fun _ _ => le_rfl,?_,?_,?_⟩
  · exact fun i hi => ((hs i hi).estimate h hm hg (hz i) q.hF).1
  · intro i hi hi'
    exact (hs i (mem_Ico.mpr ⟨hi,hi'.trans_le ht⟩)).near h hm hg (hz i) q.hF
      (hb i (mem_Ico.mpr ⟨hi,hi'⟩))
  · intro i hi hi'
    exact (hs i (mem_Ico.mpr ⟨hst.trans hi,hi'⟩)).future h hm hg (hz i) q.hF

end Kirchhoff.Unified.Stage.Passive
