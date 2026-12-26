module

public import Unified.PacketLossLift
public import Damping.TransferAlign

@[expose] public section

/-!
# Active comparison with distinct corrected parameters

The two section energies are read from the active central pairs. The
lower bound for the sum of the omitted velocities is independent of
the control constant. Neither actual field nor the first reading is
assumed constant during a flight.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs Set
open Kirchhoff.Unified.Stage.PacketLoss (launch liftPrice liftPrice_one)

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {ρ d η : ι → ℝ}
    {c : ℝ → ℝ} {x v y w : ι → ℝ → ℝ}
    {H T m ε : ℝ} {q u : ℝ × ℝ} {i : ι}

def samplePrice (H m : ℝ) := 2 + liftPrice H m

theorem samplePrice_two (hH : 0 ≤ H) (hm : 0 < m) :
    2 ≤ samplePrice H m := by
  exact le_add_of_nonneg_right (zero_le_one.trans (liftPrice_one hH hm))

theorem sample_aligned
    (a : Active A H T ρ d c x v) (b : Active A H T η 0 (stiffness A u.1 y) y w)
    (h₁ : 0 ≤ u.1) (h₂ : u.1 ≤ H)
    (hq : energy A q.1 x v 0 = q.2) (hu : energy A u.1 y w 0 = u.2)
    (hi : i ∈ A) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hs : m ≤ |v i 0 + w i 0|)
    (hε : dist q u ≤ ε)
    (hr : ∀ j ∈ A, |ρ j - η j| ≤ ε)
    (hd : ∀ j ∈ A, d j ≤ ε)
    (hz : ∀ j ∈ A, j ≠ i → deviation x v y w j ≤ ε)
    (ht : ∀ t ∈ Icc 0 T, |c t - mass A x t - q.1| ≤ ε) :
    Aligned A T (samplePrice H m * ε) ρ d η 0 c (stiffness A u.1 y) x v y w := by
  have hH := a.control.pos.le
  have hp := dist_nonneg.trans hε
  have hprice := samplePrice_two hH hm
  have he := le_mul_of_one_le_left hp (one_le_two.trans hprice)
  refine ⟨hp.trans he,fun j hj => (hr j hj).trans he,?_,?_,?_⟩
  · intro j hj
    rw [Pi.zero_apply,sub_zero,abs_of_nonneg (a.damp _ hj)]
    exact (hd j hj).trans he
  · have hs' := launch a b hH h₁ h₂ hi hx hy hm hs
      (fun j hj => hz j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      (b₀ := q.1) (by rw [hq,hu]; exact hε)
    intro j hj
    exact (hs' j hj).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_two) hp)
  intro t ht'
  rw [stiffness,add_sub_cancel_right]
  have hg : |q.1 - u.1| ≤ ε := by
    rw [Prod.dist_eq] at hε
    exact (Real.dist_eq ..).symm.trans_le (max_le_iff.mp hε).1
  exact (abs_sub_le _ q.1 _).trans (((add_le_add (ht t ht') hg).trans_eq (two_mul _).symm).trans
    (mul_le_mul_of_nonneg_right hprice hp))

end Damping.Transfer
