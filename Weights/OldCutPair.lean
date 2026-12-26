module

public import Weights.OldCutFlight

@[expose] public section

/-!
# The retained physical pairs at a step

In the receiving chart the coordinates are read through the inverse
frame. Its norm is exactly one, so the same displacement bound holds
on either side of the central flight.
-/

noncomputable section
namespace Kirchhoff.Weights.Old

open Cascade Modal Modal.Mark BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p q : Cut.Base ι} {x y : ℤ →ᵇ Coords r} {n : ℤ} {i : ι}

def pairOf (z : State ι) (i : ι) := (z.1 i,z.2 i)

theorem pair_start (p : Cut.Base ι) (z : Coords r) (h : i ≠ r) :
    pairOf (start (p,z)) i = z ⟨i,h⟩ :=
  congrFun (read_lift p.1.1 p.1.2 r z) ⟨i,h⟩

theorem pair_after {x : Coords r} (p : Cut.Base ι) (b : Cut r k) (h : i ≠ k) :
    pairOf (start (b.target (p,x))) i = b.frame.symm x ⟨i,h⟩ :=
  pair_start p _ h

theorem cut_pair_bound (hf : ∀ z, ‖b.frame z‖ = ‖z‖) (hi : i ≠ omitted r k n)
    (p q : Cut.Base ι) (x y : ℤ →ᵇ Coords r) :
    ‖pairOf (cutState b p x n) i - pairOf (cutState b q y n) i‖ ≤ ‖x n - y n‖ := by
  by_cases hn : 0 < n
  · rw [omitted,ite_eq_left hn] at hi
    simp only [cutState,ite_eq_left hn,pair_after _ _ hi]
    refine (norm_le_pi_norm (b.frame.symm (x n) - b.frame.symm (y n)) ⟨i,hi⟩).trans_eq ?_
    rw [← map_sub, ← hf, b.frame.apply_symm_apply]
  · rw [omitted,ite_eq_right hn] at hi
    simp only [cutState,ite_eq_right hn,pair_start _ _ hi]
    exact norm_le_pi_norm (x n-y n) ⟨i,hi⟩

theorem cut_target_bound (hf : ∀ z, ‖b.frame z‖ = ‖z‖)
    (hi : i ≠ omitted r k (n+1)) (hp : b.Orbit p x) (hq : b.Orbit q y) :
    ‖pairOf (cutFlow b p x n (cutTime b p x n)) i -
      pairOf (cutFlow b q y n (cutTime b q y n)) i‖ ≤ ‖x-y‖ := by
  rw [cut_next hp,cut_next hq]
  exact (cut_pair_bound hf hi _ _ x y).trans ((x-y).norm_coe_le_norm _)

end Kirchhoff.Weights.Old
