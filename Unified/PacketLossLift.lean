module

public import Damping.ArcsFrozen

@[expose] public section

/-!
# The missing velocity of a central packet

No comparison of the marked energy with the total energy is used.
The corrected parameter gives the exact active energy. The potential
is expanded at the positive stiffness of the model.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Damping.Arcs Finset

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {i : ι}
    {H T b b₀ m z : ℝ} {ρ d η : ι → ℝ} {c c' : ℝ → ℝ}
    {x v y w : ι → ℝ → ℝ}

def cap (H : ℝ) := H + 3 * H^2
def liftPrice (H m : ℝ) := 1 + (1 + cap H) * (1 + 6 * H) / m

theorem liftPrice_one (hH : 0 ≤ H) (hm : 0 < m) : 1 ≤ liftPrice H m := by
  unfold liftPrice cap
  exact le_add_of_nonneg_right (by positivity)

omit [DecidableEq ι] in
private theorem mass_zero (h : Active A H T ρ d c x v) : mass A x 0 ≤ 3*H^2 := by
  refine sum_three h.card (sq_nonneg H) ?_
  intro j hj
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((le_amp_fst ..).trans (h.initial _ hj)) 2

theorem launch (h : Active A H T ρ d c x v) (h' : Active A H T η 0 c' y w)
    (hH : 0 ≤ H) (hb : 0 ≤ b) (hb' : b ≤ H)
    (hi : i ∈ A) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|)
    (hj : ∀ j ∈ A.erase i, deviation x v y w j ≤ z)
    (hq : dist (b₀,energy A b₀ x v 0) (b,energy A b y w 0) ≤ z) :
    ∀ j ∈ A, deviation x v y w j ≤ liftPrice H m * z := by
  have hz := dist_nonneg.trans hq
  have h₀ := mass_zero h
  have hX : b + mass (A.erase i) x 0 ≤ cap H :=
    add_le_add hb' ((mass_subset_le (erase_subset i A) x 0).trans h₀)
  have hY : b + mass (A.erase i) y 0 ≤ cap H :=
    add_le_add hb' ((mass_subset_le (erase_subset i A) y 0).trans (mass_zero h'))
  have hd : distance (A.erase i) (fun _ => 1) x v y w ≤ 6*H*z := by
    unfold distance
    refine le_trans (b := 3 * (1 * (2*H) * z)) ?_ (le_of_eq (by ring))
    apply sum_three ((card_le_card (erase_subset i A)).trans h.card) (by positivity)
    intro j hj'
    have ha := erase_subset i A hj'
    have hn : Damping.Arcs.envelope x v y w j ≤ 2*H := by
      rw [two_mul]
      exact add_le_add (h.initial j ha) (h'.initial j ha)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn zero_le_one) (hj _ hj')
      (deviation_nonneg ..) (by positivity)
  obtain ⟨hx',hv'⟩ := mass_distance (B := A.erase i) (L := fun _ => 1)
    (fun _ _ => le_rfl) x v y w
  have hp := potential_change hb (mass_nonneg ..) (mass_nonneg ..) hX hY (hx'.trans hd)
  rw [Prod.dist_eq] at hq
  have h1 : |b-b₀| ≤ z := (abs_sub_comm ..).trans_le
    ((Real.dist_eq _ _).symm.trans_le ((max_le_iff.mp hq).1))
  have h2 : |energy A b₀ x v 0 - energy A b y w 0| ≤ z :=
    (Real.dist_eq _ _).symm.trans_le ((max_le_iff.mp hq).2)
  have h3 : |energy A b x v 0 - energy A b₀ x v 0| ≤ z * cap H := by
    rw [show energy A b x v 0 - energy A b₀ x v 0 = (b-b₀)*mass A x 0 by
      unfold energy potential; ring,abs_mul,abs_of_nonneg (mass_nonneg ..)]
    exact mul_le_mul h1 (h₀.trans (le_add_of_nonneg_left hH)) (mass_nonneg ..) hz
  have he := (abs_sub_le _ (energy A b₀ x v 0) _).trans (add_le_add h3 h2)
  intro j hj'
  by_cases heq : j = i
  · subst j
    rw [deviation,amp_eq,hx,hy,sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    have hl : |v i 0-w i 0| * m ≤
        (z*cap H + z + 6*H*z) + cap H*(6*H*z) := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans ?_
      rw [← abs_mul,← sq_sub_sq,low_identity hi hx hy v w b]
      exact (abs_sub ..).trans (add_le_add
        ((abs_sub ..).trans (add_le_add he (hv'.trans hd))) hp)
    rw [liftPrice,add_mul,one_mul,div_mul_eq_mul_div]
    exact ((le_div_iff₀ hm).mpr (hl.trans_eq (by ring))).trans (le_add_of_nonneg_left hz)
  exact (hj j (mem_erase.mpr ⟨heq,hj'⟩)).trans
    (le_mul_of_one_le_left hz (liftPrice_one hH hm))

end Kirchhoff.Unified.Stage.PacketLoss
