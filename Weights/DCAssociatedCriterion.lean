module

public import Weights.DCAssociatedIntegral
public import Weights.DCFlat
public import Weights.DCBump
public import Weights.Statement

@[expose] public section

/-! # The associated weight at the reciprocal derivative scale -/

noncomputable section
namespace Kirchhoff.Weights

open MeasureTheory Set Filter
open scoped ENNReal

variable {M : ℕ → ℝ} {B t : ℝ}

/-- The normalized associated function attains its supremum at every
positive argument. Only root growth and positivity are required. -/
theorem psi_attained (h0 : M 0 = 1) (hp : ∀ k, 0 < M k)
    (hg : Tendsto (fun k : ℕ => M k ^ (1 / (k : ℝ))) atTop atTop)
    (ht : 0 < t) : ∃ k, psi M t = Real.log (t^k / M k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_log_nonpos hp hg ht)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.range (N+1))
    (fun k : ℕ => Real.log (t^k / M k)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨k, le_antisymm (psi_le ?_) (log_le_psi hp hg ht k)⟩
  intro i
  rcases le_total N i with hi | hi
  · apply (hN i hi).trans
    simpa [h0] using hk 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  · exact hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem DCSequence.isWeight_psi_div (hM : DCSequence M) (hB : 0 < B) :
    IsWeight (fun x => psi M (x / B)) := by
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : 0 < x / B := div_pos (zero_lt_one.trans_le hx) hB
  exact ⟨fun x hx => psi_nonneg hM.zero hM.pos hM.growth (hd x hx),
    fun x hx y hy hxy => psi_monotoneOn hM.pos hM.growth
      (show x / B ∈ Ioi 0 from hd x hx) (show y / B ∈ Ioi 0 from hd y hy)
      (div_le_div_of_nonneg_right hxy hB.le)⟩

theorem DCSequence.finiteWeight_psi_div_iff (hM : DCSequence M) (hB : 0 < B) :
    FiniteWeight (fun x => psi M (x / B)) ↔
      Summable (fun k : ℕ => M k / M (k+1)) := by
  simpa only [FiniteWeight, inv_mul_eq_div] using
    psi_scaled_integrable_iff hM.zero hM.pos hM.convex hM.growth (inv_pos.mpr hB)

/-- The same test expressed directly as finiteness of a lower integral. -/
theorem DCSequence.lintegral_psi_div_lt_top_iff (hM : DCSequence M) (hB : 0 < B) :
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (psi M (x / B) / x^2)) < ∞ ↔
      Summable (fun k : ℕ => M k / M (k+1)) := by
  have hm : AEStronglyMeasurable (fun x => psi M (x / B) / x^2)
      (volume.restrict (Ici (1:ℝ))) := by
    simpa only [inv_mul_eq_div] using
      (psi_scaled_div_sq_aestronglyMeasurable hM.zero hM.pos hM.convex hM.growth
        (inv_pos.mpr hB)).mono_set (Ici_subset_Ioi.mpr zero_lt_one)
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ici 1)] (fun x => psi M (x / B) / x^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact div_nonneg ((hM.isWeight_psi_div hB).1 x hx) (sq_nonneg _)
  rw [← hM.finiteWeight_psi_div_iff hB, ← hasFiniteIntegral_iff_ofReal hn]
  exact ⟨fun hf => ⟨hm,hf⟩, fun hi => hi.2⟩

/-- The odd periodic subspace has the usual reciprocal quotient test.
Convergence gives a nonzero odd periodic witness flat at zero. -/
theorem DCSequence.quasiAnalytic_iff_not_summable (hM : DCSequence M) :
    QuasiAnalytic M ↔ ¬ Summable (fun k : ℕ => M k / M (k+1)) :=
  ⟨fun hq hs => hM.not_quasiAnalytic_of_summable hs hq, hM.quasiAnalytic_of_divergence⟩

open scoped ContDiff in
/-- Passing to odd periodic functions does not alter quasi-analyticity. -/
theorem DCSequence.quasiAnalytic_iff_full_line (hM : DCSequence M) :
    QuasiAnalytic M ↔
      ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → (∃ B : ℝ, 0 < B ∧ DerivBound M F B) →
        (∃ x : ℝ, ∀ k : ℕ, iteratedDeriv k F x = 0) → ∀ y, F y = 0 := by
  constructor
  · rintro hq F hF ⟨B,hB,C,hC,hb⟩ hflat
    exact dc_flat_eq_zero M hM.pos hM.convex (hM.quasiAnalytic_iff_not_summable.mp hq)
      F hF B C hB hC hb hflat
  · exact fun h F hF => h F hF.1

/-- The scale is the common Roumieu base of the two data. -/
theorem DCSequence.quasiAnalytic_iff_psi_div (hM : DCSequence M) (hB : 0 < B) :
    QuasiAnalytic M ↔ ¬ FiniteWeight (fun x => psi M (x / B)) :=
  hM.quasiAnalytic_iff_not_summable.trans (hM.finiteWeight_psi_div_iff hB).not.symm

theorem DCSequence.quasiAnalytic_iff_psi (hM : DCSequence M) :
    QuasiAnalytic M ↔ ¬ FiniteWeight (psi M) := by
  simpa only [div_one] using hM.quasiAnalytic_iff_psi_div zero_lt_one

/-- Divergence is the actual value infinity of a nonnegative integral. -/
theorem DCSequence.quasiAnalytic_iff_psi_div_top (hM : DCSequence M) (hB : 0 < B) :
    QuasiAnalytic M ↔
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (psi M (x / B) / x^2)) = ∞ := by
  rw [hM.quasiAnalytic_iff_not_summable, ← hM.lintegral_psi_div_lt_top_iff hB,
    lt_top_iff_ne_top, not_not]

theorem DCSequence.quasiAnalytic_iff_psi_top (hM : DCSequence M) :
    QuasiAnalytic M ↔
      (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (psi M x / x^2)) = ∞ := by
  simpa only [div_one] using hM.quasiAnalytic_iff_psi_div_top zero_lt_one

end Kirchhoff.Weights
