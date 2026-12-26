module

public import Kirchhoff.Gevrey.FarSumCost
public import Kirchhoff.Gevrey.ProfileCap

@[expose] public section

/-!
# Far-future transfer on shifted logarithmic clocks

The estimate holds for each real exponent greater than one. The band
width is chosen before the variation and mean-mismatch bounds. The
initial scale depends on these bounds and is independent of the cutoff.
-/

noncomputable section
namespace Kirchhoff.Gevrey.FarSum

open Real Set Finset Filter Averaging

variable {a J M W : ℝ} {L : Shift}

theorem profile_weight (ha : 1 < a) (hL : 0 < L.x) :
    Weight a (profileFactor a L) (total L) (profile L) :=
  ⟨ha, profileFactor_ge ha hL, profile_zero hL, profile_pos hL, profile_mono hL,
    profile_lower ha hL, profile_sum hL, fun Z hZ => profile_cap ha hL Z hZ⟩

theorem profile_clock (ha : 1 < a) (hL : 0 < L.x) (hj : profileFactor a L ≤ J) :
    Clock a J 2 (profile L) (ceilClock a J (profile L)) :=
  (profile_weight ha hL).ceil_clock hj

/-- Specialization to the ceiling clock. F counts the maximum number of
arcs per unit of waiting length. The small bound is relative to the label's
own waiting length, regardless of F. In particular it is uniform in the
label, including the first one, and in the truncation. -/
theorem profile_tail (ha : 1 < a) (hL : 0 < L.x)
    (hM : 1 ≤ M) (hW : 0 ≤ W) {F δ : ℝ} (hf : 1 ≤ F) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ V ≥ (0:ℝ), ∀ D₀ ≥ (0:ℝ),
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ J ≥ J₀,
        ∀ (l : ℕ) (s : Finset ℕ) (D η : ℕ → ℝ),
          (∀ j ∈ s, l + K ≤ j) →
          (∀ j ∈ s, D j ≤ D₀ + F * ceilClock a J (profile L) j * η j) →
          (∀ j ∈ s, 0 ≤ η j) → (∑ j ∈ s, η j) ≤ E₀ →
          (∑ j ∈ s, generationCost M (freq a W l j) (F * ceilClock a J (profile L) j) V (D j)) ≤
            δ * ceilClock a J (profile L) l := by
  have hF := zero_lt_one.trans_le hf
  have hw := profile_weight ha hL
  obtain ⟨K₀, hk⟩ := choose_budget ha (by positivity : 0 ≤ F*2) M hW (div_pos hδ hF)
  refine ⟨K₀, ?_⟩
  intro K hK V hV D₀ hd
  obtain ⟨J₀, hj, E₀, he, hb⟩ := hk K hK hw V D₀
  refine ⟨max J₀ (profileFactor a L), hj.trans (le_max_left ..), E₀, he, ?_⟩
  intro J hJ l s D η hfar hD hn hsum
  have ht := profile_clock ha hL ((le_max_right ..).trans hJ)
  have hc := ht.mul hf hw
  obtain ⟨hcap, hsmall⟩ := hb J ((le_max_left ..).trans hJ)
  apply (hc.sum_cost hw hcap hM hW hV hfar hd hD hn hsum).trans
  apply (mul_le_mul_of_nonneg_right hsmall (hc.positive hw l).le).trans
  rw [← mul_assoc, div_mul_cancel₀ _ hF.ne']

/-- For every requested loss δ, choose the width before the trial-dependent
constants and then choose a lower threshold for the clock scale. The result
applies to every finite block of far-future generations and either direction
of propagation. This is the direct oscillator version of profile_tail. -/
theorem profile_product (ha : 1 < a) (hL : 0 < L.x)
    (M : ℝ) (hW : 0 ≤ W) {F δ : ℝ} (hf : 1 ≤ F) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ V ≥ (0:ℝ), ∀ D₀ ≥ (0:ℝ),
      ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ J ≥ J₀,
        ∀ {l j₀ N : ℕ} {U : ℕ → ℕ → Arc} {n : ℕ → ℕ} {b : ℕ → ℕ → ℝ} {η : ℕ → ℝ},
          l + K ≤ j₀ →
          (∀ i ≤ N, Chain M (U i) (n i)) →
          (∀ i < N, (U i (n i)).S (U i (n i)).T = (U (i+1) 0).S 0) →
          (∀ i ≤ N, ∀ k ≤ n i, Admissible M (b i k)) →
          (∀ i ≤ N, ∀ k ≤ n i, (U i k).ρ ≤ freq a W l (j₀ + i)) →
          (∀ i ≤ N, ↑(n i + 1) ≤ F * ceilClock a J (profile L) (j₀ + i)) →
          (∀ i ≤ N, variation (b i) (n i) ≤ V) →
          (∀ i ≤ N, mismatch (U i) (b i) (n i) ≤
            D₀ + F * ceilClock a J (profile L) (j₀ + i) * η (j₀ + i)) →
          (∀ i ≤ N, 0 ≤ η (j₀ + i)) →
          (∑ i ∈ range (N+1), η (j₀ + i)) ≤ E₀ →
          Distortion (δ * ceilClock a J (profile L) l)
            ((U 0 0).S 0) ((U N (n N)).S (U N (n N)).T) := by
  have hF := zero_lt_one.trans_le hf
  have hw := profile_weight ha hL
  obtain ⟨K₀, hk⟩ := choose_budget ha (by positivity : 0 ≤ F*2) M hW (div_pos hδ hF)
  refine ⟨K₀, ?_⟩
  intro K hK V hV D₀ hd
  obtain ⟨J₀, hj, E₀, he, hb⟩ := hk K hK hw V D₀
  refine ⟨max J₀ (profileFactor a L), hj.trans (le_max_left ..), E₀, he, ?_⟩
  intro J hJ l j₀ N U n b η hfar ht hjoin href hr hcount hvar hD hn hsum
  have hc := (profile_clock ha hL ((le_max_right ..).trans hJ)).mul hf hw
  obtain ⟨hcap, hsmall⟩ := hb J ((le_max_left ..).trans hJ)
  have hp := hc.product hw hcap hW hV hd hfar ht hjoin href hr hcount hvar hD hn hsum
  apply hp.mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
  apply (mul_le_mul_of_nonneg_right hsmall (hc.positive hw l).le).trans
  rw [← mul_assoc, div_mul_cancel₀ _ hF.ne']

end Kirchhoff.Gevrey.FarSum

#print axioms Kirchhoff.Gevrey.FarSum.profile_weight
#print axioms Kirchhoff.Gevrey.FarSum.profile_clock
#print axioms Kirchhoff.Gevrey.FarSum.profile_tail
#print axioms Kirchhoff.Gevrey.FarSum.profile_product
