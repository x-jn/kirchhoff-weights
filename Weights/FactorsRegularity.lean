module

public import Weights.FactorsHomogeneous

@[expose] public section

/-!
# Regularity of the common coefficient and its mean

The derivative is taken jointly in stiffness, energy, the two frequencies
and the normalized period parameter. It gives one Lipschitz constant on
each compact subset of the return chart.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled.Homogeneous

open Modal Modal.Mark Cascade Cascade.MarkTemplates
open Set Filter Function Topology MeasureTheory
open scoped ContDiff NNReal Interval

variable {b : Return} (F : b.Family) {x : Data₂}

theorem smooth {u : Data₂ × ℝ} (hu : u.1 ∈ F.base) :
    ContDiffAt ℝ 1 (fun w : Data₂ × ℝ => (orbit F w.1).curve w.2) u := by
  let q (x : Data₂) : Point := (x,F.point x)
  have hq : ContDiffAt ℝ ∞ q u.1 := contDiffAt_id.prodMk (F.contDiffAt_point hu)
  have ht : ContDiffAt ℝ ∞ (fun w : Data₂ × ℝ => period F w.1 * w.2) u :=
    ((F.contDiffAt_period hu).comp u contDiffAt_fst).mul contDiffAt_snd
  have hv : ContDiffAt ℝ ∞
      (fun w : Data₂ × ℝ => arc (q w.1) (period F w.1 * w.2)) u := by
    have hh := (contDiffAt_arc (b.valid (F.source hu)) (period F u.1 * u.2)).comp u
      ((hq.comp u contDiffAt_fst).prodMk ht)
    simpa only [comp_def] using hh
  have hc := (contDiff_coeff (ι := Fin 2) 0 1).contDiffAt.comp u (hv.of_le (by simp))
  have hβ : ContDiffAt ℝ 1 (fun w : Data₂ × ℝ => w.1.1.1) u := by fun_prop
  simp only [comp_def, coeff, zero_add] at hc
  exact hβ.add hc

theorem continuous_curve (hx : x ∈ F.base) : Continuous (orbit F x).curve := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (smooth F (u := (x,t)) hx).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

theorem lipschitz {S : Set Data₂} (hs : IsCompact S) (hS : S ⊆ F.base) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ y ∈ S,
      (∀ u ∈ Icc (0:ℝ) 1, |(orbit F x).curve u - (orbit F y).curve u| ≤ C * dist x y) ∧
      |(orbit F x).meanValue - (orbit F y).meanValue| ≤ C * dist x y := by
  have hl : LocallyLipschitzOn (S ×ˢ Icc (0:ℝ) 1)
      (fun w : Data₂ × ℝ => (orbit F w.1).curve w.2) := by
    intro u hu
    obtain ⟨C, t, ht, hC⟩ := (smooth F (u := u) (hS hu.1)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact (hs.prod isCompact_Icc)
  let C : ℝ := (L:ℝ) + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro x hx y hy
  have hh (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      |(orbit F x).curve u - (orbit F y).curve u| ≤ C * dist x y := by
    have h := hL.dist_le_mul (x,u) ⟨hx,hu⟩ (y,u) ⟨hy,hu⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  refine ⟨hh,?_⟩
  have hi := (continuous_curve F (hS hx)).intervalIntegrable (0:ℝ) 1 (μ := volume)
  have hj := (continuous_curve F (hS hy)).intervalIntegrable (0:ℝ) 1 (μ := volume)
  rw [Old.Period.meanValue, Old.Period.meanValue, Old.mean, Old.mean,
    ← intervalIntegral.integral_sub hi hj, ← Real.norm_eq_abs]
  have hv (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖(orbit F x).curve t - (orbit F y).curve t‖ ≤ C * dist x y := by
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact hh t ⟨ht.1.le,ht.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hv

end Kirchhoff.Weights.Coupled.Homogeneous
