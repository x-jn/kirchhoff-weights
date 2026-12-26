module

public import Damping.TerminalFamilyBounds

@[expose] public section

/-!
# A Borel representative of an arbitrary string multiplier

The hypothesis on the waiting arrays bounds the original function on
the full positive half-line, even if the function is not measurable.
The sine series sees only the positive integer values.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.WaitFamily

open Filter Set

variable {a A θ : ℝ} {g : ℝ → ℝ} {V S H : ℝ → ℕ → ℝ}

theorem linear_growth (w : WaitFamily a A θ g V S H) (hA : 0 < A) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, 0 ≤ g x ∧ g x ≤ G * (1+x) := by
  obtain ⟨R,hs,hm,hr⟩ := (w.schedules.and
    (w.majorant.and (eventually_ge_atTop A⁻¹))).exists
  have hR : 1 ≤ A * R := (div_le_iff₀' hA).mp (by simpa only [one_div] using hr)
  have hV := zero_le_one.trans (hs.one 0)
  have hG := mul_nonneg hs.apos.le hV
  have hcap (j : ℕ) : a ^ j ≤ A * Damping.Waits.freq R a j := by
    rw [Damping.Waits.freq,← mul_assoc]
    exact le_mul_of_one_le_left (pow_nonneg hs.apos.le _) hR
  refine ⟨a * V R 0,hG,fun x hx => ⟨w.nonneg x hx,?_⟩⟩
  refine (le_add_of_nonneg_left zero_le_one : g x ≤ 1 + g x).trans ?_
  rcases le_or_gt x 1 with h|h
  · refine (hm 0 x hx (h.trans (by simpa only [pow_zero] using hcap 0))).trans ?_
    exact (le_mul_of_one_le_left hV w.growth.le).trans
      (le_mul_of_one_le_right hG (le_add_of_nonneg_right hx))
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h.le w.growth
  have hstep : V R (j+1) ≤ a ^ (j+1) * V R 0 := by
    simpa only [zero_add] using Damping.Waits.geom_step_iterate hs.apos.le hs.step 0 (j+1)
  calc
    _ ≤ V R (j+1) := hm _ x hx (hj'.le.trans (hcap _))
    _ ≤ a^(j+1) * V R 0 := hstep
    _ = a * V R 0 * a^j := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hj.trans (le_add_of_nonneg_left zero_le_one)) hG

/-- Retain exactly the values on the sine spectrum. -/
def sineRestriction (g : ℝ → ℝ) : ℝ → ℝ := (range freq).indicator g

theorem sineRestriction_freq (g : ℝ → ℝ) (n : ℕ) :
    sineRestriction g (freq n) = g (freq n) :=
  indicator_of_mem (mem_range_self n) _

theorem measurable_sineRestriction (g : ℝ → ℝ) : Measurable (sineRestriction g) := by
  intro B _
  by_cases hb : 0 ∈ B
  · apply MeasurableSet.of_compl
    apply ((countable_range freq).mono _).measurableSet
    intro x hx
    by_contra h
    exact hx (show sineRestriction g x ∈ B by rw [sineRestriction,indicator_of_notMem h]; exact hb)
  apply ((countable_range freq).mono _).measurableSet
  intro x hx
  by_contra h
  change sineRestriction g x ∈ B at hx
  rw [sineRestriction,indicator_of_notMem h] at hx
  exact hb hx

theorem sine_growth (w : WaitFamily a A θ g V S H) (hA : 0 < A) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, 0 ≤ sineRestriction g x ∧
      sineRestriction g x ≤ G * (1 + x) := by
  obtain ⟨G,hG,h⟩ := w.linear_growth hA
  refine ⟨G,hG,?_⟩
  intro x hx
  by_cases he : x ∈ range freq
  · rw [sineRestriction,indicator_of_mem he]
    exact h x hx
  rw [sineRestriction,indicator_of_notMem he]
  exact ⟨le_rfl,by positivity⟩

end Kirchhoff.Unified.Stage.WaitFamily
