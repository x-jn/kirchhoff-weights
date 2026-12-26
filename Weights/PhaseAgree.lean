module

public import Weights.PhaseTame

@[expose] public section

/-!
# Independence of unchosen steps and counts

At the right endpoint of an incoming half-stay the next factor can
already belong to the new edge. Equality of transfer arrays is needed
only strictly before the old terminal middle.
-/

noncomputable section
namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions
open scoped Classical

variable {S H : ℕ → ℝ} {e f : ℕ → ℕ} {K M j s n t : ℕ}
    {r : HalfStay.Route} {T U : Label → ℕ → Op} {d : HalfStay.Data}
    {A P Z : ℕ → Op} {E : ℕ → ℝ} {B q δ η : ℝ}

theorem Regular.prefix (h : Regular d (sample d A s n) P E B q δ)
    (ht : s+n ≤ t) (hf : d.out → s+n < t) (hA : ∀ k < t, A k = Z k) :
    Regular d (sample d Z s n) P E B q δ := by
  have he (k) (hk : k < n) : (sample d Z s n).A k = (sample d A s n).A k := by
    by_cases ho : d.out
    · simp only [sample,ite_eq_left ho,reverseOp,mirror,← hA _ (by omega : s+n-(k+1) < t)]
    simp only [sample,ite_eq_right ho,shift,← hA _ (by omega : s+k < t)]
  refine ⟨?_,?_,?_,h.tv,h.nonneg,h.sum,?_⟩
  · intro k hk
    rw [he k hk]
    exact h.det k hk
  · intro k hk
    rw [he k hk]
    exact h.close k hk
  · intro ho
    change ‖Z (s+n) - d.flight‖ ≤ δ
    rw [← hA _ (hf ho)]
    exact h.flight ho
  · intro k hk
    rw [he k hk]
    exact h.tail k hk

theorem half_agree (S H : ℕ → ℝ) (he : ∀ j < M, e j = f j) (hj : j/2 < M) :
    halfCut S H e j = halfCut S H f j ∧
    halfEnd S H e j = halfEnd S H f j ∧
    blockLength S H e j = blockLength S H f j := by
  have h₁ : halfCut S H e j = halfCut S H f j := by
    unfold halfCut
    split
    · exact middle_agree he hj.le
    exact in_agree he (Nat.succ_le_of_lt hj)
  have h₂ : halfEnd S H e j = halfEnd S H f j := by
    obtain ⟨m,hm⟩ : ∃ m, j = 2*m ∨ j = 2*m+1 := ⟨j/2,by omega⟩
    rcases hm with rfl|rfl
    · rw [halfEnd_even,halfEnd_even]
      exact out_agree he (by omega)
    rw [halfEnd_odd,halfEnd_odd]
    exact middle_agree he (by omega)
  exact ⟨h₁,h₂,by rw [blockLength,blockLength,h₁,h₂]⟩

theorem half_end_le (S H : ℕ → ℝ) (e : ℕ → ℕ) (hj : j/2 < M) :
    halfEnd S H e j ≤ middle S H e M := by
  rw [← halfCut_even]
  exact (block_order ..).2.trans (halfCut_mono S H e (by omega))

theorem flight_lt_middle (S H : ℕ → ℝ) (e : ℕ → ℕ) (hj : j/2 < M)
    (ho : j%2 = 0) : halfEnd S H e j < middle S H e M := by
  rw [halfEnd,ite_eq_left ho]
  exact out_lt_middle _ _ _ hj

theorem RegularPath.agree (h : RegularPath r S H e K M T B q δ)
    (he : ∀ j < M, e j = f j)
    (hTU : ∀ i k, k < middle S H e M → T i k = U i k)
    (hd : ∀ i k, (U i k).det = 1) :
    RegularPath r S H f K M U B q δ := by
  refine ⟨hd,?_⟩
  intro i j hj
  have hm := (mem_retained.mp hj).2
  obtain ⟨h₁,_,h₂⟩ := half_agree S H he hm
  obtain ⟨P,E,hp⟩ := h.2 i j hj
  refine ⟨P,E,?_⟩
  rw [observed,← h₁,← h₂]
  unfold observed at hp
  exact hp.prefix ((block_end ..).le.trans (half_end_le _ _ _ hm))
    (fun ho => (block_end ..).le.trans_lt (flight_lt_middle _ _ _ hm ho)) (hTU i)

theorem RoutePass.agree (h : RoutePass r S H e T K M η)
    (he : ∀ j < M, e j = f j)
    (hTU : ∀ i k, k < middle S H e M → T i k = U i k) :
    RoutePass r S H f U K M η := by
  have hx : ∀ i a b, MarkTest K r.H i a b → b ≤ M →
      pathScore S H f (beforeFlight r) (incoming r) U i a b =
      pathScore S H e (beforeFlight r) (incoming r) T i a b := by
    refine cutScore_prefix (fun _ ht => (out_agree he ht).symm)
      (fun _ ht => (in_agree he ht).symm) ?_
    intro i a b _ hb s _ hs
    exact (hTU i s (hs.trans_le ((in_le_middle ..).trans
      ((middle_strict S H e).monotone hb)))).symm
  intro i a b t hb
  rw [hx i a b t hb]
  exact h i a b t hb

end Kirchhoff.Weights.Phase
