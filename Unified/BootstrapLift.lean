module

public import Damping.ArcsFrozen

@[expose] public section

/-!
# The low velocity on an appended edge

The two active energies use different stiffness offsets. The difference
of the offsets multiplies the reference mass, which is uniformly bounded.
This comparison uses only the active chart and the two scalar parameters.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Bootstrap

open Damping.Arcs Finset

variable {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    {β H T r b m J V z : ℝ} {W ρ d η : ι → ℝ}
    {x v y w : ι → ℝ → ℝ} {i : ι}

def liftPrice (H m J V : ℝ) :=
  J + ((1 + ceiling H)*V + (1+2*ceiling H)*(6*H*J)) / m

theorem liftPrice_nonneg (hH : 0 ≤ H) (hm : 0 < m) (hJ : 0 ≤ J) (hV : 0 ≤ V) :
    0 ≤ liftPrice H m J V := by
  have ht := hH.trans (ceiling_ge hH)
  unfold liftPrice
  positivity

theorem active_input (h : Bounded (B ∪ A) β H T r W ρ d x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hBA : Disjoint B A) (hc : A.card ≤ 3)
    (hi : i ∈ A) (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|)
    (hz : 0 ≤ z) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hj : ∀ j ∈ A.erase i, deviation x v y w j ≤ J*z)
    (hq : dist (parameter (B ∪ A) B β x v 0) (b,energy A b y w 0) ≤ z*V) :
    ∀ j ∈ A, deviation x v y w j ≤ liftPrice H m J V * z := by
  have ht := Set.left_mem_Icc.mpr h.time
  have hH := h.toWindow.pos
  have hC := h.control.pos
  let b₀ := stiffness B β x 0
  have hb : 0 ≤ b₀ := h.beta.le.trans (stiffness_ge ..)
  have hX : b₀ + mass (A.erase i) x 0 ≤ 2*ceiling H := by
    have ht' := h.sub_coeff (Finset.Subset.refl _) ht
    rw [mass_union hBA,← add_assoc] at ht'
    exact ((add_le_add le_rfl (mass_subset_le (erase_subset i A) x 0)).trans
      ht').trans (by linarith)
  have hM : mass A y 0 ≤ ceiling H :=
    (le_add_of_nonneg_left h'.beta.le).trans (h'.sub_coeff (Finset.Subset.refl _) ht)
  have hY : b₀ + mass (A.erase i) y 0 ≤ 2*ceiling H := by
    rw [two_mul]
    exact add_le_add (h.sub_coeff subset_union_left ht)
      ((mass_subset_le (erase_subset i A) y 0).trans hM)
  have hd : distance (A.erase i) (fun _ => 1) x v y w ≤ 6*H*J*z := by
    unfold distance
    refine le_trans (b := 3 * (1 * (2*H) * (J*z))) ?_ (le_of_eq (by ring))
    apply sum_three ((card_le_card (erase_subset i A)).trans hc) (by positivity)
    intro j hj'
    have ha := erase_subset i A hj'
    have hn : envelope x v y w j ≤ 2*H := by
      rw [two_mul]
      exact add_le_add (h.amp_le (subset_union_right ha) ht) (h'.amp_le ha ht)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn zero_le_one) (hj _ hj')
      (deviation_nonneg ..) (by positivity)
  obtain ⟨hx',hv'⟩ := mass_distance (B := A.erase i) (L := fun _ => 1)
    (fun _ _ => le_rfl) x v y w
  have hp := potential_change hb (mass_nonneg ..) (mass_nonneg ..) hX hY (hx'.trans hd)
  rw [Prod.dist_eq,parameter,activeEnergy_eq hBA] at hq
  have h1 : |b₀-b| ≤ z*V := (Real.dist_eq _ _).symm.trans_le ((max_le_iff.mp hq).1)
  have h2 : |energy A b₀ x v 0 - energy A b y w 0| ≤ z*V :=
    (Real.dist_eq _ _).symm.trans_le ((max_le_iff.mp hq).2)
  have h3 : |energy A b y w 0 - energy A b₀ y w 0| ≤ z*V * ceiling H := by
    rw [show energy A b y w 0 - energy A b₀ y w 0 = (b-b₀)*mass A y 0 by
      unfold energy potential; ring,abs_mul,abs_sub_comm,abs_of_nonneg (mass_nonneg ..)]
    exact mul_le_mul h1 hM (mass_nonneg ..) (by positivity)
  have he := (abs_sub_le _ (energy A b y w 0) _).trans (add_le_add h2 h3)
  intro j hj'
  by_cases heq : j = i
  · subst j
    rw [deviation,amp_eq,hx,hy,sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    have hl : |v i 0-w i 0| * m ≤
        (z*V + z*V*ceiling H + 6*H*J*z) + (2*ceiling H)*(6*H*J*z) := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans ?_
      rw [← abs_mul,← sq_sub_sq,low_identity hi hx hy v w b₀]
      exact (abs_sub ..).trans (add_le_add
        ((abs_sub ..).trans (add_le_add he (hv'.trans hd))) hp)
    rw [liftPrice,add_mul,div_mul_eq_mul_div]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hJ hz))
    exact (le_div_iff₀ hm).mpr (hl.trans_eq (by ring))
  refine (hj j (mem_erase.mpr ⟨heq,hj'⟩)).trans (mul_le_mul_of_nonneg_right ?_ hz)
  exact le_add_of_nonneg_right (by positivity)

end Kirchhoff.Unified.Stage.Bootstrap
