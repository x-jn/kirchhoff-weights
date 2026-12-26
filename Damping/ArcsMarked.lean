module

public import Damping.ArcsCompare

@[expose] public section

/-!
# Dependence of a marked transfer on the parameter

The coefficient offset and the active energy can both change. We
estimate the omitted signed velocity from the prescribed energies
and the remaining coordinates. The argument does not assume that a
small chart distance already bounds the omitted coordinate.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff

def markedLip (H m : ℝ) :=
  1 + (1 + H*H + (1 + ceiling H) * (6 * H)) / m

variable {ι : Type*} {A : Finset ι} {β b H T D m τ u κ ν t s : ℝ}
  {η : ι → ℝ} {x v y w : ι → ℝ → ℝ} {i l : ι}

theorem markedLip_ge (hH : 0 ≤ H) (hm : 0 < m) : 1 ≤ markedLip H m := by
  have hc := hH.trans (ceiling_ge hH)
  unfold markedLip
  exact le_add_of_nonneg_right (by positivity)

theorem Bounded.mass_le (h : Bounded A b H T 0 0 η 0 y w)
    {J : Finset ι} (hJ : J ⊆ A) :
    mass J y 0 ≤ H * H :=
  (mass_subset_le hJ y _).trans
    ((le_add_of_nonneg_right (mass_nonneg A w 0)).trans
      (h.phase_le (left_mem_Icc.mpr h.time)))

theorem Bounded.energy_shift (h : Bounded A b H T 0 0 η 0 y w)
    (hb : |β-b| ≤ D) :
    |energy A b y w 0 - energy A β y w 0| ≤ D * (H*H) := by
  rw [show energy A b y w 0 - energy A β y w 0 = (b-β) * mass A y 0 by
    unfold energy potential; ring, abs_mul, abs_sub_comm b β,
    abs_of_nonneg (mass_nonneg _ _ _)]
  exact mul_le_mul hb (h.mass_le (Finset.Subset.refl A))
    (mass_nonneg _ _ _) ((abs_nonneg _).trans hb)


variable [DecidableEq ι]

theorem Bounded.chart_difference (h : Bounded A β H T 0 0 η 0 x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hn : A.card ≤ 3) (hD : 0 ≤ D)
    (hd : ∀ j ∈ A.erase i, deviation x v y w j ≤ D) :
    distance (A.erase i) 1 x v y w ≤ 6 * H * D := by
  have hH := h.toWindow.pos.le
  have h₀ := left_mem_Icc.mpr h.time
  rw [show 6 * H * D = 3 * ((2*H)*D) by ring]
  apply sum_three (Finset.card_erase_le.trans hn) (by positivity)
  intro j hj
  have hA := Finset.mem_of_mem_erase hj
  have hu : envelope x v y w j ≤ 2*H := by
    rw [two_mul]
    exact add_le_add (h.amp_le hA h₀) (h'.amp_le hA h₀)
  rw [Pi.one_apply,one_mul]
  exact mul_le_mul hu (hd j hj) (amp_nonneg _ _) (by positivity)

theorem Bounded.marked_input (h : Bounded A β H T 0 0 η 0 x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hn : A.card ≤ 3) (hi : i ∈ A)
    (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|) (hb : |β-b| ≤ D)
    (he : |energy A β x v 0 - energy A b y w 0| ≤ D)
    (hd : ∀ j ∈ A.erase i, deviation x v y w j ≤ D) :
    ‖sample A x v 0 - sample A y w 0‖ ≤ markedLip H m * D := by
  have hH := h.toWindow.pos.le
  have hC := hH.trans (ceiling_ge hH)
  have hD := (abs_nonneg _).trans hb
  have hD' := le_mul_of_one_le_left hD (markedLip_ge hH hm)
  apply sample_diff (hD.trans hD')
  intro j hj
  by_cases hji : j = i
  · subst j

    have hsub := Finset.erase_subset i A
    have hi₀ := h.chart_difference h' hn hD hd
    have hδ := (mass_distance (B := A.erase i) (L := 1) (fun _ _ => le_rfl) x v y w)
    have hX := hδ.1.trans hi₀
    have hV := hδ.2.trans hi₀
    have hp := potential_change h.beta.le (mass_nonneg _ _ _) (mass_nonneg _ _ _)
      (h.sub_coeff hsub (left_mem_Icc.mpr h.time))
      ((add_le_add h.upper (h'.mass_le hsub)).trans (ceiling_upper h.one)) hX
    have he' := (abs_sub_le (energy A β x v 0) (energy A b y w 0) (energy A β y w 0)).trans
      (add_le_add he (h'.energy_shift hb))
    rw [amp_eq,hx,hy,sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    have hq : |v i 0 - w i 0| ≤
        (D + D * (H*H) + 6*H*D + ceiling H * (6*H*D)) / m := by
      rw [le_div_iff₀ hm,mul_comm]
      refine (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans ?_
      rw [← abs_mul, ← sq_sub_sq, low_identity hi hx hy]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add he' hV)) hp)
    refine hq.trans ?_
    rw [markedLip,add_mul,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left hD)
    exact le_of_eq (by ring)
  · exact (hd j (Finset.mem_erase.mpr ⟨hji,hj⟩)).trans hD'


theorem meet_marked (h : Bounded A β H T 0 0 η 0 x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hn : A.card ≤ 3) (hi : i ∈ A) (hl : l ∈ A)
    (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|) (hb : |β-b| ≤ D)
    (he : |energy A β x v 0 - energy A b y w 0| ≤ D)
    (hd : ∀ j ∈ A.erase i, deviation x v y w j ≤ D)
    (ht : Hit T τ u κ ν (η l) (x l) (v l) t) (hs : Hit T τ u κ ν (η l) (y l) (w l) s) :
    Meeting A A β b H T 0 0 η 0 η x v y w l τ u κ ν t s (markedLip H m * D) :=
  meet_ideal h h' hn hl ht hs
    (hb.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hb)
      (markedLip_ge h.toWindow.pos.le hm)))
    (h.marked_input h' hn hi hx hy hm hv hb he hd)

/-- The two marked arcs can vary in both components of q. The chart
Lipschitz bound at the marks is an input from the reference family. -/
theorem marked_transfer {L : ℝ}
    (h : Bounded A β H T 0 0 η 0 x v)
    (h' : Bounded A b H T 0 0 η 0 y w)
    (hn : A.card ≤ 3) (hi : i ∈ A) (hl : l ∈ A)
    (hx : x i 0 = 0) (hy : y i 0 = 0)
    (hm : 0 < m) (hv : m ≤ |v i 0 + w i 0|) (hL : 1 ≤ L)
    (hd : ∀ j ∈ A.erase i, deviation x v y w j ≤
      L * ‖(β,energy A β x v 0) - (b,energy A b y w 0)‖)
    (ht : Hit T τ u κ ν (η l) (x l) (v l) t) (hs : Hit T τ u κ ν (η l) (y l) (w l) s)
    (R : ℝ) :
    ‖Rop 0 (curve A β T x) R t - Rop 0 (curve A b T y) R s‖ ≤
      passiveShift (ceiling H) T ν * markedLip H m * L * |R| *
        ‖(β,energy A β x v 0) - (b,energy A b y w 0)‖ := by

  let D := ‖(β,energy A β x v 0) - (b,energy A b y w 0)‖
  have hh : D ≤ L * D := le_mul_of_one_le_left (norm_nonneg _) hL
  have hβ : |β-b| ≤ L * D := (le_amp_fst _ _).trans hh
  have he : |energy A β x v 0 - energy A b y w 0| ≤ L * D := (le_amp_snd _ _).trans hh
  have hp := meet_marked h h' hn hi hl hx hy hm hv hβ he hd ht hs
  exact (hp.passive_ideal R).trans_eq (by unfold D; ac_rfl)

end Damping.Arcs
