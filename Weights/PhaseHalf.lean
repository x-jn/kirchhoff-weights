module

public import Weights.PhaseEdge
public import Weights.PhaseRank

@[expose] public section

/-!
# Passage from scalar tests to chronological rank-one gluing

Each outgoing half includes its actual flight. Elliptic factors are the
exact propagators. The rank factors for hyperbolic returns use the actual
outgoing flight applied to the limiting vector. This convention makes the
gap scalar exactly the tested score, even across a change of generation.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit Finset

variable {i : Label} {K M a b r s : ℕ} {E : Label → ℕ → Prop}
    {δ B η : ℝ} {S₀ H : ℕ → ℝ} {e : ℕ → ℕ}
    {f : ℕ → Op} {v : ℕ → Plane} {w : ℕ → Row} {T : Label → ℕ → Op}
    {α : Label → ℕ → Plane} {β : Label → ℕ → Row}

/-- Even indices are middles. Odd indices are immediately after flights. -/
def halfCut (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (r : ℕ) :=
  if r%2 = 0 then middle S₀ H e (r/2) else inCut S₀ H e (r/2+1)

@[simp] theorem halfCut_even (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    halfCut S₀ H e (2*m) = middle S₀ H e m := by
  rw [halfCut, ite_eq_left (show 2*m%2 = 0 by omega),show 2*m/2 = m by omega]

theorem halfCut_odd (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    halfCut S₀ H e (2*m+1) = inCut S₀ H e (m+1) := by
  rw [halfCut, ite_eq_right (show (2*m+1)%2 ≠ 0 by omega),show (2*m+1)/2 = m by omega]

theorem halfCut_in (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) :
    halfCut S₀ H e (2*m-1) = inCut S₀ H e m := by
  cases m with
  | zero => simpa [inCut] using halfCut_even S₀ H e 0
  | succ m => rw [show 2*(m+1)-1 = 2*m+1 by omega,halfCut_odd]

theorem halfCut_mono (S₀ H : ℕ → ℝ) (e : ℕ → ℕ) :
    Monotone (halfCut S₀ H e) := by
  apply monotone_nat_of_le_succ
  intro r
  obtain ⟨m,hm⟩ : ∃ m, r = 2*m ∨ r = 2*m+1 := ⟨r/2, by omega⟩
  rcases hm with rfl|rfl
  · rw [halfCut_even,halfCut_odd,inCut_next]
    exact (middle_le_out ..).trans (Nat.le_succ _)
  · rw [halfCut_odd,show 2*m+1+1 = 2*(m+1) by omega,halfCut_even]
    exact in_le_middle ..

/-- Grouping successive transfers according to a monotone list of cuts.
The formula also allows empty pieces. -/
theorem group_travel {U : ℕ → Op} {p : ℕ → ℕ} (hp : Monotone p)
    (h : ∀ j, a ≤ j → j < a+b → f j = travel U (p j) (p (j+1))) :
    segment f a b = travel U (p a) (p (a+b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [segment_succ, h _ (by omega) (by omega), ih (fun j hj hk => h j hj (by omega)),
      show a+(b+1) = a+b+1 by omega]
    exact (travel_split _ (hp (by omega : a ≤ a+b)) (hp (by omega : a+b ≤ a+b+1))).symm

theorem past_halves (hM : introEdge i ≤ M) (K : ℕ) :
    2*introEdge i - 2*(4*(i.1-K)) ≤ 2*(4*K+3) ∧
    ∀ j, 2*(4*(i.1-K)) ≤ j → j < 2*introEdge i → j/2 ∈ retained K M i := by
  have hu := past_card_le K i
  rw [past_card] at hu
  refine ⟨by omega,?_⟩
  intro j hj hk
  apply past_retained hM
  rw [pastBand, mem_Ico]
  omega

theorem future_halves (K M : ℕ) (i : Label) :
    2*min (4*(i.1+K+1)) M - 2*(removeEdge i+1) ≤ 2*(4*K+3) ∧
    ∀ j, 2*(removeEdge i+1) ≤ j → j < 2*min (4*(i.1+K+1)) M →
      j/2 ∈ retained K M i := by
  have hu := future_card_le K (i.1+K+1) i
  rw [future_card,min_self] at hu
  refine ⟨by omega,?_⟩
  intro j hj hk
  rw [mem_retained]
  refine ⟨mem_union_right _ ?_,by omega⟩
  rw [futureBand,mem_Ico,min_self]
  omega

theorem gap_score
    (g : Gap (retained K M) E i (2*a) (2*b-1))
    (ell : ∀ j, j/2 ∈ retained K M i → ¬E i (halfMark j) →
      f j = travel (T i) (halfCut S₀ H e j) (halfCut S₀ H e (j+1)))
    (hα : v (2*a) = T i (outCut S₀ H e a) (α i a))
    (hβ : w (2*b-1) = β i b) :
    w (2*b-1) (segment f (2*a+1) (2*b-1-(2*a+1)) (v (2*a))) =
      pathScore S₀ H e α β T i a b := by
  have hlt := g.lt
  have heq : 2*a+1+(2*b-1-(2*a+1)) = 2*b-1 := by omega
  have hs : inCut S₀ H e (a+1) ≤ inCut S₀ H e b := by
    rw [← halfCut_odd, ← halfCut_in S₀ H e b]
    exact halfCut_mono _ _ _ hlt
  have hs' : outCut S₀ H e a ≤ inCut S₀ H e (a+1) := Nat.le_succ _
  have hseg : segment f (2*a+1) (2*b-1-(2*a+1)) =
      travel (T i) (inCut S₀ H e (a+1)) (inCut S₀ H e b) := by
    rw [← halfCut_odd, ← halfCut_in S₀ H e b]
    refine (group_travel (halfCut_mono S₀ H e) (U := T i) ?_).trans ?_
    · intro j hj hk
      exact ell j (g.covered j (by omega) (by omega)) (g.between j (by omega) (by omega))
    · rw [heq]
  rw [hα,hβ,hseg,pathScore,cutScore,travel_split _ hs' hs,inCut_next,travel_one]
  rfl

/-- All gluing factors are bounded below, either by the pairing at one
hyperbolic mark or by the scalar test for two consecutive such marks. -/
theorem chain_from_tests
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hcost : δ*B^2 ≤ η)
    (hp : Pass K E M (pathScore S₀ H e α β T) η)
    (hyp : ∀ j, j/2 ∈ retained K M i → E i (halfMark j) →
      f j = rank (v j) (w j) ∧ δ ≤ ‖rank (v j) (w j)‖ ∧ ‖v j‖ ≤ B ∧ ‖w j‖ ≤ B)
    (ell : ∀ j, j/2 ∈ retained K M i → ¬E i (halfMark j) →
      Lower δ (f j) ∧ f j = travel (T i) (halfCut S₀ H e j) (halfCut S₀ H e (j+1)))
    (hout : ∀ m, m ∈ retained K M i → E i m →
      v (2*m) = T i (outCut S₀ H e m) (α i m))
    (hin : ∀ m, 0 < m → m-1 ∈ retained K M i → E i m → w (2*m-1) = β i m)
    (pair : ∀ m, 0 < m → m-1 ∈ retained K M i → m ∈ retained K M i → E i m →
      η ≤ |w (2*m) (v (2*m-1))|)
    (cov : ∀ j, a ≤ j → j < a+b → j/2 ∈ retained K M i) :
    δ^(2*b) ≤ ‖segment f a b‖ := by
  refine chain_lower hδ hδ' (fun j hj h => ⟨(hyp j hj h).1,(hyp j hj h).2.1⟩)
    (fun j hj h => (ell j hj h).1) ?_ cov
  intro j k g
  have hj := g.covered _ le_rfl g.lt.le
  have hk := g.covered _ g.lt.le le_rfl
  refine gap_relative hδ.le hcost (hyp _ hj g.left).2.2.1 (hyp _ hk g.right).2.2.2 ?_
  rcases gap_cases g with ⟨m,hm,rfl,rfl⟩ | ⟨x,y,rfl,rfl,t,hy⟩
  · rw [show 2*m-(2*m-1+1) = 0 by omega,segment_zero]
    rw [show (2*m-1)/2 = m-1 by omega] at hj
    rw [show 2*m/2 = m by omega] at hk
    have he := g.right
    rw [show halfMark (2*m) = m by unfold halfMark; omega] at he
    exact pair m hm hj hk he
  · have hl := t.lt
    rw [show 2*x/2 = x by omega] at hj
    rw [show (2*y-1)/2 = y-1 by omega] at hk
    rw [gap_score g (fun j hj h => (ell j hj h).2) (hout x hj t.left)
      (hin y (by omega) hk t.right)]
    exact hp i x y t hy

end Kirchhoff.Weights.Phase
