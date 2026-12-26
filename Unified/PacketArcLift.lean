module

public import Damping.ArcsEntry

@[expose] public section

/-!
# Signed mixed entry with a fixed shift of the missing velocity

Both moment offsets can vary with the input. The kinetic correction
already includes the change in total energy and the completed square
of the mean spectral velocity. The remaining translation is independent
of the active input and therefore cancels in the mixed difference.
-/

noncomputable section

namespace Damping.Arcs

open Kirchhoff
open Kirchhoff.Gevrey.EventDiff
open Kirchhoff.Cascade.ShortArcs (state_le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def lowShift (i : ι) (μ : ℝ) : Modal.State ι :=
  (0,fun j => if j = i then μ else 0)

def packetEntry (H E m : ℝ) := entrySize H E m + 1

theorem packetEntry_ge {β E m : ℝ} (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) :
    1 ≤ packetEntry β E m :=
  (entrySize_bounds hβ hE hm).1.trans (le_add_of_nonneg_right zero_le_one)

theorem lowShift_norm (i : ι) (μ : ℝ) : ‖lowShift i μ‖ ≤ |μ| := by
  apply state_le (abs_nonneg μ)
  intro j
  by_cases hj : j = i <;> simp [lowShift,hj]

variable {i : ι} {x y : Modal.Mark.Chart ι} {θ β E m ε D μ X V Y W : ℝ}

theorem shifted_small (hθ : |θ| = 1)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hX : |X| ≤ ε) (hV : |V| ≤ ε) (hμ : |μ| ≤ ε) :
    ‖sectionLift i θ β E X V x - lowShift i μ - start i θ β E x‖ ≤
      packetEntry β E m * ε := by
  rw [sub_right_comm,packetEntry,add_mul,one_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ((lowShift_norm _ _).trans hμ))
  rw [sectionLift,start,orient_sub]
  exact (orient_norm hθ _ _).trans ((lift_small hβ hE hm he hsmall hx hX hV).trans
    (mul_le_mul_of_nonneg_right (entrySize_bounds hβ hE hm).2.2.2 ((abs_nonneg _).trans hμ)))


theorem shifted_entry (hn : Fintype.card ι ≤ 3) (hθ : |θ| = 1)
    (hβ : 0 ≤ β) (hE : 0 ≤ E) (hm : 0 < m) (hD : 0 ≤ D)
    (he : ε ≤ 1) (hsmall : (β+E+3)*ε ≤ m^2/2)
    (hx : m^2 ≤ Modal.Mark.margin β E 0 0 i x)
    (hy : m^2 ≤ Modal.Mark.margin β E 0 0 i y)
    (hd : ∀ j, j ≠ i → ‖x j - y j‖ ≤ D)
    (hX : |X| ≤ ε) (hV : |V| ≤ ε) (hY : |Y| ≤ ε) (hW : |W| ≤ ε) (hμ : |μ| ≤ ε)
    (hXY : |X - Y| ≤ ε*D) (hVW : |V - W| ≤ ε*D) :
    Entry (packetEntry β E m * ε) (packetEntry β E m * D)
      (sectionLift i θ β E X V x - lowShift i μ)
      (sectionLift i θ β E Y W y - lowShift i μ)
      (start i θ β E x) (start i θ β E y) := by
  obtain ⟨h₁,h₂,h₃⟩ := lift_diff hn hβ hE hm hD he hsmall hx hy hd hX hV hY hW hXY hVW
  obtain ⟨_,hf,hl,_⟩ := entrySize_bounds hβ hE hm
  have hs := packetEntry_ge hβ hE hm
  have hε := (abs_nonneg _).trans hμ
  have hp : entrySize β E m ≤ packetEntry β E m := le_add_of_nonneg_right zero_le_one
  have hg := mul_le_mul_of_nonneg_right (hf.trans hp) hD
  refine ⟨shifted_small hθ hβ hE hm he hsmall hx hX hV hμ,
    shifted_small hθ hβ hE hm he hsmall hy hY hW hμ,?_,?_,?_⟩
  · rw [sub_sub_sub_cancel_right,sectionLift,sectionLift,orient_sub]
    exact (orient_norm hθ _ _).trans (h₁.trans hg)
  · rw [start,start,orient_sub]
    exact (orient_norm hθ _ _).trans (h₃.trans hg)
  rw [sub_sub_sub_cancel_right,sectionLift,sectionLift,start,start,orient_sub,orient_sub,
    orient_sub]
  exact (orient_norm hθ _ _).trans (h₂.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (hl.trans hp) hε)
    (le_mul_of_one_le_left hD hs) hD (mul_nonneg (zero_le_one.trans hs) hε)))

end Damping.Arcs
