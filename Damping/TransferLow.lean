module

public import Damping.TransferComparison
public import Damping.ArcsDrift

@[expose] public section

/-!
# Recovering a low pair when gluing two arcs

The parameter and section coordinate are sufficient. The target can
itself be the source of a different edge, hence both active energies
below have to use the active set of the earlier arc.
-/

noncomputable section
namespace Damping.Transfer

open Damping.Arcs
open Finset Real

variable {ι : Type*} [DecidableEq ι] {A : Finset ι}
variable {x v y w : ι → ℝ → ℝ} {t s β η C D E : ℝ} {i : ι}

private theorem remove_mass (hi : i ∈ A) (x : ι → ℝ → ℝ) (s : ℝ) :
    mass (A.erase i) x s + x i s ^ 2 = mass A x s := sum_erase_add _ _ hi

theorem two_potentials {X Y : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : β+X ≤ C) (hy : η+Y ≤ C)
    (hb : |β-η| ≤ E) (hd : |X-Y| ≤ D) :
    |potential β X - potential η Y| ≤ C*D + E*C := by
  have hu : |(β+X+(η+Y))/2| ≤ C := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hx, hy]
  have hv : |(X+Y)/2| ≤ C := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hx, hy, hβ, hη]
  have he : potential β X - potential η Y =
      ((β+X+(η+Y))/2)*(X-Y) + (β-η)*((X+Y)/2) := by
    unfold potential
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb))

def gapPrice (C H D E : ℝ) := D + C * (E + 2*C*D + (H * (2*C*D) + E*H))

/-- The sign and transversality enter through the sum of the velocities.
The estimate has no factor depending on the size of the ambient set. -/
theorem low_recovery {H : ℝ}
    (hi : i ∈ A) (hx : x i t = 0) (hy : y i s = 0)
    (hs : 1 ≤ C * |v i t + w i s|) (hC : 0 ≤ C)
    (hxv : ∀ j ∈ A, |x j t| ≤ C ∧ |v j t| ≤ C)
    (hyw : ∀ j ∈ A, |y j s| ≤ C ∧ |w j s| ≤ C)
    (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hc : stiffness A β x t ≤ H) (hc' : stiffness A η y s ≤ H)
    (hq : |β-η| ≤ E) (he : |energy A β x v t - energy A η y w s| ≤ E)
    (hd : activeGap (A.erase i) x v y w t s ≤ D) :
    activeGap A x v y w t s ≤ gapPrice C H D E := by
  have hsub := erase_subset i A
  have hx' : mass (A.erase i) x t = mass A x t := by
    simpa only [hx, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using remove_mass hi x t
  have hy' : mass (A.erase i) y s = mass A y s := by
    simpa only [hy, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using remove_mass hi y s
  have hmx := active_mass (I := A.erase i) hC
    (fun j hj => (hxv j (hsub hj)).1) (fun j hj => (hyw j (hsub hj)).1) v w
  rw [hx', hy'] at hmx
  have hp := two_potentials hβ hη (mass_nonneg _ _ _) (mass_nonneg _ _ _) hc hc' hq
    (hmx.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  have hmv := active_mass (I := A.erase i) hC
    (fun j hj => (hxv j (hsub hj)).2) (fun j hj => (hyw j (hsub hj)).2) x y
  have hz : activeGap (A.erase i) v x w y t s = activeGap (A.erase i) x v y w t s :=
    sum_congr rfl (fun _ _ => add_comm _ _)
  rw [hz] at hmv
  have hv := hmv.trans (mul_le_mul_of_nonneg_left hd (by positivity))

  have hi' : v i t ^ 2 - w i s ^ 2 =
      (energy A β x v t - energy A η y w s) -
      (mass (A.erase i) v t - mass (A.erase i) w s) -
      (potential β (mass A x t) - potential η (mass A y s)) := by
    rw [energy, energy, ← remove_mass hi v, ← remove_mass hi w]
    ring
  have hl : |v i t - w i s| ≤ C*(E + 2*C*D + (H*(2*C*D)+E*H)) := by
    calc
      _ ≤ C * |v i t + w i s| * |v i t - w i s| :=
        le_mul_of_one_le_left (abs_nonneg _) hs
      _ = C * |v i t ^ 2 - w i s ^ 2| := by rw [mul_assoc, ← abs_mul, ← sq_sub_sq]
      _ ≤ _ := by
        rw [hi']
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add he hv)) hp)) hC
  have hg : activeGap (A.erase i) x v y w t s + (|x i t-y i s| + |v i t-w i s|) =
      activeGap A x v y w t s := sum_erase_add _ _ hi
  rw [← hg, hx, hy, sub_zero, abs_zero, zero_add]
  exact add_le_add hd hl

end Damping.Transfer
