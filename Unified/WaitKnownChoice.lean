module

public import Unified.TrialBandBounds

@[expose] public section

/-!
# One band for the fixed geometry and the supplied exponent

The cutoff can be taken large enough for both exponents. The two
bounds are imposed before the period and the factor array are chosen.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff.Weights.Coupled Filter
open scoped Topology

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s} {ϑ : ℝ}

theorem BandBounds.choices_general (b : BandBounds c) (h : s.Available) (hθ : ϑ < 1) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ᶠ K : ℕ in atTop,
      ∀ (p : ℕ) [NeZero p], 2*K+6 < p → ∃ z : Param p, BandChoice b μ K z ∧
        Transfer.Width s.a s.L⁻¹ (max s.A s.L) b.Z (Real.exp (-s.δ)) ϑ (μ/4) K := by
  have hc : 0 < s.L⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (le_max_left ..))
  have hB : 1 ≤ max s.A s.L := s.cap.trans (le_max_left ..)
  have hZ : 0 < b.Z := (Real.exp_pos _).trans_le b.large
  filter_upwards [h,b.choices h] with μ hμ hchoice
  have ha : 0 < μ/4 := div_pos hμ.1 (by norm_num)
  filter_upwards [hchoice,Transfer.eventually_width s.grows hθ hc hB hZ ha
      (Real.exp (-s.δ))] with K hK hwide
  intro p hp hsize
  obtain ⟨z,hz⟩ := hK p hsize
  exact ⟨z,hz,hwide⟩

end Damping.Clusters.Certified
