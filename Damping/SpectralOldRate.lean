module

public import Damping.SpectralOldClock

@[expose] public section

/-!
# A fixed constant for every retained section

The sum runs over the four possible cardinalities of the active
set. The constant is independent of the lengths of the old and
new histories, the frequency threshold and the number of packets.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster

open Finset
open Damping.Arcs (ceiling)

variable {ι : Type*} {A : Finset ι} {β H T δ η m E J w Δ d t r L : ℝ}

def oldCharge (A : Finset ι) (β H T δ η m : ℝ) :=
  |lossConstant (ceiling H) T (chartMoment H) * chartFactor A β (chartMoment H) δ| * |T| +
    |durationConstant (ceiling H) T (chartMoment H)| * |oldTiming A β H T δ η m|

def oldPrice (A : Finset ι) (β H T δ η m : ℝ) :=
  |markedFactor A β (chartMoment H) δ| +
    (|oldTiming A β H T δ η m| + |oldStiffness A β H T δ|) +
    oldCharge A β H T δ η m

def oldRate (β H T δ η m E J : ℝ) :=
  1 + (∑ j ∈ range 4, oldPrice (range j) β H T δ η m) * |E + J + 2|

theorem oldPrice_nonneg (A : Finset ι) (β H T δ η m : ℝ) :
    0 ≤ oldPrice A β H T δ η m := by
  unfold oldPrice oldCharge
  positivity

theorem oldRate_one (β H T δ η m E J : ℝ) : 1 ≤ oldRate β H T δ η m E J :=
  le_add_of_nonneg_right (mul_nonneg
    (sum_nonneg fun _ _ => oldPrice_nonneg ..) (abs_nonneg _))

theorem oldPrice_bound (hA : A.card ≤ 3) (hw : 0 ≤ w) (hΔ : 0 ≤ Δ)
    (hu : Δ ≤ (E+J+2)*w) :
    oldPrice A β H T δ η m * Δ ≤ oldRate β H T δ η m E J * w := by
  have he : oldPrice A β H T δ η m = oldPrice (range A.card) β H T δ η m := by
    simp only [oldPrice,oldCharge,oldTiming,markedCost,oldStiffness,markedFactor,chartFactor,
      activeFactor,card_range]
  have hp : oldPrice A β H T δ η m ≤
      ∑ j ∈ range 4, oldPrice (range j) β H T δ η m :=
    he.trans_le (single_le_sum (f := fun j => oldPrice (range j) β H T δ η m)
      (fun _ _ => oldPrice_nonneg ..) (mem_range.mpr (by omega)))
  rw [oldRate,add_mul,mul_assoc,one_mul]
  exact (mul_le_mul hp (hu.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hw))
    hΔ ((oldPrice_nonneg ..).trans hp)).trans (le_add_of_nonneg_left hw)

theorem oldPrice_mark (A : Finset ι) (β H T δ η m : ℝ) :
    markedFactor A β (chartMoment H) δ ≤ oldPrice A β H T δ η m := by
  unfold oldPrice oldCharge
  refine (le_abs_self _).trans ?_
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem oldPrice_arc (A : Finset ι) (β H T δ η m : ℝ) :
    oldTiming A β H T δ η m + oldStiffness A β H T δ ≤ oldPrice A β H T δ η m := by
  unfold oldPrice oldCharge
  refine (add_le_add (le_abs_self _) (le_abs_self _)).trans ?_
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem oldPrice_loss (hΔ : 0 ≤ Δ) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ T) (hd : |d| ≤ oldTiming A β H T δ η m * Δ)
    (hl : |L| ≤ r * (lossConstant (ceiling H) T (chartMoment H) *
      (chartFactor A β (chartMoment H) δ * Δ) * t +
      durationConstant (ceiling H) T (chartMoment H) * |d|)) :
    |L| ≤ r * (oldPrice A β H T δ η m * Δ) := by
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ hr)
  refine le_trans (b := oldCharge A β H T δ η m * Δ) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hΔ)
  unfold oldCharge
  rw [add_mul, ← mul_assoc, mul_right_comm _ |T| Δ, mul_assoc _ |oldTiming A β H T δ η m|]
  exact add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_abs_self _) hΔ) (ht'.trans (le_abs_self _))
    ht (by positivity)) (mul_le_mul (le_abs_self _)
      (hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hΔ))
      (abs_nonneg _) (abs_nonneg _))

end Kirchhoff.Weights.Cluster

