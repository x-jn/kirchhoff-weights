module

public import Kirchhoff.Gevrey.Scale
public import Kirchhoff.Gevrey.FixedArcsClock
public import Kirchhoff.Gevrey.ShiftTail

@[expose] public section

/-!
# Remaining lifetime for the real power clock

A telescoping comparison with a real power gives two-sided bounds
throughout each generation, including its two endpoints. The duration
hypotheses are exactly the envelopes preserved by compactness.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Real Set Filter
open Duration (start)
open Cascade.Trial.ArcTable (fixedLower fixedUpper)
open scoped Topology

variable {L : Shift} {a R l u : ℝ} {J M : ℕ} {d : ℕ → ℝ}

def timeLo (J : ℕ) (L : Shift) (R l : ℝ) := 4*l*(J:ℝ)^2*L.x^L.p/R
def timeHi (J M : ℕ) (a : ℝ) (L : Shift) (R u : ℝ) := 8*u*(3+2*(M:ℝ)+2*a)*(J:ℝ)^2*L.x^L.p/R

/-- The auxiliary constants are independent of the generation and of
the finite truncation. The term for the following wait is included. -/
theorem time_envelopes (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u) (M j : ℕ) :
    timeLo J L R l / (L.x+j)^L.p ≤ fixedLower (H a L J) a R l j ∧
    fixedUpper (H a L J) M a R u j ≤ timeHi J M a L R u / (L.x+j)^L.p := by
  have ha' := zero_lt_one.trans ha
  constructor
  · unfold fixedLower timeLo
    apply le_trans _ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H_lower a L J j) (by positivity : 0 ≤ 4*l))
      (by positivity : 0 ≤ R*a^j))
    rw [FarSum.profile, Real.div_rpow hL.le (by positivity)]
    exact le_of_eq (by field_simp)
  · have hstep : 1 + 2*(M:ℝ) + 2*H a L J j + H a L J (j+1) ≤
        (3 + 2*(M:ℝ) + 2*a) * (2 * (J:ℝ)^2 * a^j * FarSum.profile L j) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left ((clock ha hL hg hJ).upper j)
        (by positivity : 0 ≤ 3 + 2*(M:ℝ) + 2*a))
      have hone := H_one_le ha hL hg hJ j
      have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) M) hone
      linarith only [hone, hm, H_next ha hL hg hJ j]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep
      (by positivity : 0 ≤ 4*u)) (by positivity : 0 ≤ R*a^j)).trans_eq
    rw [FarSum.profile, Real.div_rpow hL.le (by positivity), timeHi]
    field_simp
    ring

/-- In the limit of the fixed arcs the entire interval of generation j
has remaining lifetime comparable to the power 1-p of the shifted index. -/
theorem remaining_fixed (ha : 1 < a) (hL : 0 < L.x) (hg : 1 < a * FarSum.profile L 1)
    (hJ : 1 ≤ J) (hR : 0 < R) (hl : 0 < l) (hu : 0 < u)
    (hd : ∀ j : ℕ, d j ∈ Icc (fixedLower (H a L J) a R l j)
      (fixedUpper (H a L J) M a R u j)) :
    Summable d ∧ ∀ (j : ℕ) (t : ℝ), t ∈ Icc (start d j) (start d (j+1)) →
      timeLo J L R l / ((L.p-1) * (1+1/L.x)^(L.p-1)) * powerTail L j ≤ (∑' k, d k) - t ∧
      (∑' k, d k) - t ≤ timeHi J M a L R u * ((1+1/L.x)^L.p/(L.p-1)) * powerTail L j := by
  have ha' := zero_lt_one.trans ha
  have hJ' : 0 < J := hJ
  have hc : 0 < timeLo J L R l := by unfold timeLo; positivity
  have hC : 0 < timeHi J M a L R u := by unfold timeHi; positivity
  have h (j : ℕ) := time_envelopes ha hL hg hJ hR hl hu M j
  have h' (j : ℕ) := (h j).1.trans (hd j).1
  have hs : Summable d := Summable.of_nonneg_of_le
    (fun j : ℕ => (div_pos hc (by positivity : 0 < (L.x+j)^L.p)).le.trans (h' j))
    (fun j => (hd j).2) (Cascade.Trial.ArcTable.fixedUpper_summable ha
      (duration ha hL hg hJ).1 M R u)
  exact ⟨hs, fun _ _ ht => remaining hL hc hC hs
    (fun j => ⟨h' j, (hd j).2.trans (h j).2⟩) ht⟩

#print axioms remaining_fixed

end Kirchhoff.Gevrey.Scale
