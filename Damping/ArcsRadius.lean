module

public import Damping.ArcsEntry

@[expose] public section

/-!
# A uniform neighborhood for the chart root

At the reference chart the omitted squared velocity has a fixed
lower bound. The following estimates apply to arbitrary neighboring
chart entries and do not presuppose an admissible perturbed root.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Gevrey.EventDiff (pos2 vel2 coord_bound active_margin)

def rootRadius (β E : ℝ) := (1 + (β + 3 * (E+3)^2)) * (6 * (E+3))

variable {ι : Type*} {I : Finset ι} {D E β m : ℝ}

theorem sum_square_gap (hn : I.card ≤ 3) (hE : 0 ≤ E) (hD : 0 ≤ D) (hd : D ≤ 1)
    (f g : ι → ℝ) (hg : ∀ j ∈ I, |g j| ≤ E+2)
    (hfg : ∀ j ∈ I, |f j - g j| ≤ D) :
    (∑ j ∈ I, f j ^ 2) ≤ 3 * (E+3)^2 ∧
    (∑ j ∈ I, g j ^ 2) ≤ 3 * (E+3)^2 ∧
    |(∑ j ∈ I, f j ^ 2) - ∑ j ∈ I, g j ^ 2| ≤ 6 * (E+3) * D := by
  have hf (j) (hj : j ∈ I) : |f j| ≤ E+3 := by
    calc
      _ ≤ |f j - g j| + |g j| := by
        simpa only [sub_add_cancel] using abs_add_le (f j - g j) (g j)
      _ ≤ E+3 := by linarith only [hfg j hj, hg j hj, hd]
  have hp (j) (hj : j ∈ I) : |g j| ≤ E+3 := by linarith only [hg j hj]
  have hs (f : ι → ℝ) (hb : ∀ j ∈ I, |f j| ≤ E+3) :
      (∑ j ∈ I, f j ^ 2) ≤ 3 * (E+3)^2 := by
    apply sum_three hn (sq_nonneg _)
    intro j hj
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb j hj) _
  refine ⟨hs f hf, hs g hp, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show 6 * (E+3) * D = 3 * ((2 * (E+3)) * D) by ring]
  apply sum_three hn (by positivity)
  intro j hj
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith only [hf j hj, hp j hj]))
    (hfg j hj) (abs_nonneg _) (by positivity)


variable [Fintype ι] [DecidableEq ι] {i : ι} {a b : Modal.Mark.Chart ι}

theorem margin_near (hn : Fintype.card ι ≤ 3) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hd : D ≤ 1)
    (hm : 0 ≤ Modal.Mark.margin β E 0 0 i b)
    (hgap : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    |Modal.Mark.margin β E 0 0 i a - Modal.Mark.margin β E 0 0 i b| ≤
      rootRadius β E * D := by
  have hc : (Finset.univ.erase i).card ≤ 3 := (Finset.card_le_univ _).trans hn
  have hx := sum_square_gap hc hE hD hd (fun j => (a j).1) (fun j => (b j).1)
    (fun j hj => (coord_bound hβ hm j (Finset.mem_erase.mp hj).1).1)
    (fun j hj => (le_amp_fst _ _).trans (hgap j (Finset.mem_erase.mp hj).1))
  have hv := sum_square_gap hc hE hD hd (fun j => (a j).2) (fun j => (b j).2)
    (fun j hj => (coord_bound hβ hm j (Finset.mem_erase.mp hj).1).2)
    (fun j hj => (le_amp_snd _ _).trans (hgap j (Finset.mem_erase.mp hj).1))
  have ha : 0 ≤ pos2 i a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ pos2 i b := Finset.sum_nonneg fun _ _ => sq_nonneg _

  have hp := potential_change hβ ha hb (add_le_add (le_refl β) hx.1)
    (add_le_add (le_refl β) hx.2.1) hx.2.2
  rw [active_margin, active_margin]
  rw [show E - vel2 i a - β * pos2 i a - pos2 i a ^ 2 / 2 -
      (E - vel2 i b - β * pos2 i b - pos2 i b ^ 2 / 2) =
      -(vel2 i a - vel2 i b) - (potential β (pos2 i a) - potential β (pos2 i b)) by
    unfold potential; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add hv.2.2 hp).trans_eq (by unfold rootRadius; ring)

theorem margin_positive (hn : Fintype.card ι ≤ 3) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hd : D ≤ 1)
    (hm : 2*m^2 ≤ Modal.Mark.margin β E 0 0 i b)
    (hs : rootRadius β E * D ≤ m^2)
    (hgap : ∀ j, j ≠ i → ‖a j - b j‖ ≤ D) :
    m^2 ≤ Modal.Mark.margin β E 0 0 i a := by
  have hh := margin_near hn hβ hE hD hd ((by positivity : 0 ≤ 2*m^2).trans hm) hgap
  linarith only [hm,hs,(abs_le.mp hh).1]

end Damping.Arcs
