module

public import Weights.PhaseAtoms

@[expose] public section

/-!
# The inner endpoint survives replacement of the outgoing flight

The last factor of a past band is incoming. The first factor of a
future band has the prescribed kernel before any flight, hence also
after the actual flight. Both claims allow empty bands.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.BandLimit

variable {r : HalfStay.Route} {K M : ℕ} {i : Label} {v : Plane}
    {S H : ℕ → ℝ} {e : ℕ → ℕ} {T : Label → ℕ → Op}

def endMark (K M : ℕ) (i : Label) := min (4*(i.1+K+1)) M

def futureStart (S H : ℕ → ℝ) (e : ℕ → ℕ) (i : Label) :=
  middle S H e (removeEdge i+1)

def futureStop (S H : ℕ → ℝ) (e : ℕ → ℕ) (K M : ℕ) (i : Label) :=
  middle S H e (endMark K M i)

theorem start_le_intro (hK : 1 ≤ K) (i : Label) :
    4*(i.1-K) ≤ introEdge i := by
  obtain ⟨l,d⟩ := i
  cases d <;> simp [introEdge] <;> omega

theorem remove_le_end (K : ℕ) (hi : removeEdge i+1 ≤ M) :
    removeEdge i+1 ≤ endMark K M i := by
  refine le_min ?_ hi
  obtain ⟨l,d⟩ := i
  cases d <;> simp only [removeEdge] <;> omega

theorem past_order (S H : ℕ → ℝ) (e : ℕ → ℕ) (hK : 1 ≤ K) (i : Label) :
    pastStart S H e K i ≤ pastStop S H e i :=
  (middle_strict S H e).monotone (start_le_intro hK i)

theorem future_order (S H : ℕ → ℝ) (e : ℕ → ℕ) (K : ℕ) (hi : removeEdge i+1 ≤ M) :
    futureStart S H e i ≤ futureStop S H e K M i :=
  (middle_strict S H e).monotone (remove_le_end K hi)

theorem past_image (hin : r.model.Inner i .past v) (hv : ‖v‖ = 1)
    (hn : 2*introEdge i - 2*(4*(i.1-K)) ≠ 0) :
    defect (segment (comparison r S H e T i) (2*(4*(i.1-K)))
      (2*introEdge i - 2*(4*(i.1-K)))) v = 0 := by
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨hh,hv'⟩ := hin
  have hx : r.H i (halfMark (2*introEdge i-1)) := by
    rw [show halfMark (2*introEdge i-1) = introEdge i by unfold halfMark; omega]
    exact hh
  rw [hn']
  refine past_defect hv ?_ hv'
  rw [show 2*(4*(i.1-K))+n = 2*introEdge i-1 by omega,
    comparison,ite_eq_left hx,image_odd _ _ _ _ _ _ (by omega)]

theorem future_kernel (hin : r.model.Inner i .future v) (hv : ‖v‖ = 1)
    (hn : 2*endMark K M i - 2*(removeEdge i+1) ≠ 0) :
    defect (adjugate (segment (comparison r S H e T i) (2*(removeEdge i+1))
      (2*endMark K M i - 2*(removeEdge i+1)))) v = 0 := by
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨hh,hv'⟩ := hin
  let m := removeEdge i+1
  have hx : r.H i (halfMark (2*m)) := by
    rw [show halfMark (2*m) = m by unfold halfMark; omega]
    exact hh
  rw [hn']
  refine future_defect hv ?_ n
  change comparison r S H e T i (2*m) v = 0
  rw [comparison,ite_eq_left hx,image_even,return_even]
  change r.model.w i (2*m) v • r.model.v i (2*m) = 0 at hv'
  change r.model.w i (2*m) v •
    T i (outCut S H e m) (adjugate (r.flight i m) (r.model.v i (2*m))) = 0
  rw [← map_smul,← map_smul,hv',map_zero,map_zero]

end Kirchhoff.Weights.Phase
