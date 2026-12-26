module

public import Damping.ArcsActive
public import Damping.TransferArc
public import Damping.TransferComparison

@[expose] public section

/-!
# Stopped active comparisons for both passive regimes

One alignment controls the normalized coefficient profile as well as
the non-low active chart at the target. On the reference side we
retain the original function, even if it is defined beyond the hit.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs
open Kirchhoff.Weights.Old (Period)
open Set Real

variable {ι : Type*} {A : Finset ι} {ρ d η e : ι → ℝ}
variable {c b : ℝ → ℝ} {x v y w z u : ι → ℝ → ℝ}
variable {H T ε τ r σ m D S E : ℝ} {i : ι}

def alignmentPrice (H T m : ℝ) :=
  (1+H) * max (activePair H T/m) (activeCoeff H T)

theorem aligned_period (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (hi : i ∈ A) (hx : Hit T τ r σ m (ρ i) (x i) (v i) D)
    (hy : Hit T τ r σ m (η i) (y i) (w i) S) :
    Period.Close (physical c D) (Period.ofPhysical b S) (alignmentPrice H T m * ε) := by
  have hs := p.stop h h' hi hx hy
  have hD : Icc (0:ℝ) D ⊆ Icc 0 T := Icc_subset_Icc_right hx.mem.2
  have hS : Icc (0:ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hy.mem.2
  rw [alignmentPrice, mul_assoc]
  refine Period.Close.of_physical hx.mem.1 hy.mem.1 h.control.pos.le ?_ ?_
    (hs.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p.nonneg)) ?_
  · intro t ht s hu
    rw [extend_eq c ht, extend_eq c hu]
    exact h.control.increment (hD ht) (hD hu)
  · exact fun _ ht _ hu => h'.control.increment (hS ht) (hS hu)
  · intro t ht
    have hm : t ∈ Icc (0:ℝ) D := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    rw [extend_eq _ hm]
    exact (p.coeff h h' (hD hm)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) p.nonneg)

theorem stoppedError_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (hm : 0 < m) :
    0 ≤ stoppedError H T m := by
  have hp := activePair_nonneg hH hT
  exact add_nonneg hp (mul_nonneg (activeSpeed_nonneg hH T) (div_nonneg hp hm.le))

theorem amp_sub_swap (x v y w : ℝ) :
    amp (x-y) (v-w) = amp (y-x) (w-v) := by
  rw [amp_eq, amp_eq, abs_sub_comm x, abs_sub_comm v]

theorem aligned_target [DecidableEq ι] (p : Aligned A T ε ρ d η e c b x v y w)
    (h : Active A H T ρ d c x v) (h' : Active A H T η e b y w)
    (hi : i ∈ A) (hx : Hit T τ r σ m (ρ i) (x i) (v i) D)
    (hy : Hit T τ r σ m (η i) (y i) (w i) S) (hE : 0 ≤ E)
    (hp : ∀ j ∈ A.erase i, amp (z j 0 - y j S) (u j 0 - w j S) ≤ E) :
    activeGap (A.erase i) z u x v 0 D ≤ 6 * (E + stoppedError H T m * ε) := by
  have hs := p.stop h h' hi hx hy
  have hh := stoppedError_nonneg h.control.pos.le h.control.time hx.margin
  have ha := (Finset.card_le_card (Finset.erase_subset i A)).trans h.card
  have he := p.nonneg
  rw [show (6:ℝ) = 3 * 2 by norm_num, mul_assoc]
  refine sum_three ha (by positivity) ?_
  intro j hj
  have hj' := Finset.erase_subset i A hj
  have hz := (amp_dist (z j 0) (u j 0) (y j S) (w j S) (x j D) (v j D)).trans
    (add_le_add (hp j hj) ((amp_sub_swap _ _ _ _).trans_le (hs.2 j hj')))
  rw [two_mul]
  exact add_le_add ((le_amp_fst _ _).trans hz) ((le_amp_snd _ _).trans hz)

end Damping.Transfer
