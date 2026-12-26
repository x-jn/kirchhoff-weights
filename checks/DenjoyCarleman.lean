module

import Solution

open Kirchhoff Kirchhoff.Weights MeasureTheory Set
open scoped ENNReal

example {M : ℕ → ℝ} (h : DCSequence M) :
    QuasiAnalytic M ↔
    (∫⁻ x in Ici (1:ℝ), ENNReal.ofReal (psi M x / x^2)) = ∞ :=
  h.quasiAnalytic_iff_psi_top

example {M : ℕ → ℝ} (h : DCSequence M) (hq : QuasiAnalytic M)
    {f g : ℝ → ℝ} (hf : Roumieu M f) (hg : Roumieu M g) :
    GlobalString f g := dc_global h hq hf hg

example {M : ℕ → ℝ} (h : DCSequence M)
    (hn : ¬ QuasiAnalytic M) : BeurlingBreakdown M :=
  (dc_breakdown_iff h).mpr hn

example {M : ℕ → ℝ} (h : DCSequence M) :
    QuasiAnalytic M ↔ (∀ f g, Roumieu M f → Roumieu M g → GlobalString f g) :=
  dc_global_iff h

#print axioms Kirchhoff.Weights.DCSequence.quasiAnalytic_iff_full_line
#print axioms Kirchhoff.Weights.DCSequence.quasiAnalytic_iff_psi_top
#print axioms Kirchhoff.Weights.dc_global
#print axioms Kirchhoff.Weights.dc_diagonal
#print axioms Kirchhoff.Weights.dc_breakdown_of_finite
#print axioms Kirchhoff.Weights.dc_breakdown_iff
#print axioms Kirchhoff.Weights.dc_global_iff
#print axioms Kirchhoff.Weights.dc_global_smooth
