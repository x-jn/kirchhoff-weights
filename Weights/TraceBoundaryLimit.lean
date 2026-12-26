module

public import Weights.TraceBoundaryFlux

/-!
# Comparing the weak flux with a vertical derivative

When the signed normal flux dominates a fixed multiple of a vertical
normal component, a cutoff on the positive side preserves the comparison.
Only the undifferentiated cutoff enters the dominated convergence step.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set MeasureTheory Filter Function Real
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {F : Fin d → Space d → ℝ}
  {g ρ B : Space d → ℝ}

private theorem cut_norm (ρ : Space d → ℝ) (m : ℕ) (x : Space d) : ‖cut ρ m x‖ ≤ 1 := by
  unfold cut
  rw [Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

private theorem cut_int (hρ : ContDiff ℝ ∞ ρ) (hB : Integrable B (μ Ω)) (m : ℕ) :
    Integrable (fun x => cut ρ m x * B x) (μ Ω) :=
  hB.bdd_mul (cut_smooth hρ m).continuous.aestronglyMeasurable
    (Eventually.of_forall (cut_norm ρ m))

private theorem convergence (ho : IsOpen Ω) (hρ : ContDiff ℝ ∞ ρ) (hB : Integrable B (μ Ω))
    (hpos : ∀ x ∈ Ω, B x ≠ 0 → 0 < ρ x) :
    Tendsto (fun m => ∫ x, cut ρ m x * B x ∂μ Ω) atTop (𝓝 (∫ x, B x ∂μ Ω)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖B x‖)
    (fun m => (cut_int hρ hB m).aestronglyMeasurable) hB.norm ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_norm ρ m x)
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    by_cases he : B x = 0
    · simp [he]
    simpa only [one_mul] using (cut_limit (hpos x hx he)).mul_const (B x)

private def probeCut (φ : Probe d) (hρ : ContDiff ℝ ∞ ρ) (m : ℕ) : Probe d :=
  ⟨cut ρ m * φ.f,(cut_smooth hρ m).mul φ.smooth,φ.compact.mul_left,subset_univ _⟩

private theorem integral_cut_zero (hρ : ContDiff ℝ ∞ ρ) (φ : Probe d)
    (hpatch : ∀ x ∈ tsupport φ.f, x ∈ Ω ↔ 0 < ρ x) (m : ℕ) (j : Fin d) :
    (∫ x, partialD j (probeCut φ hρ m).f x ∂μ Ω) = 0 := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans
    (integral_derivative (probeCut φ hρ m) j)
  intro x hx
  have hh : (probeCut φ hρ m).f =ᶠ[𝓝 x] 0 := by
    by_cases hs : x ∈ tsupport φ.f
    · have hz : ρ x ≤ 0 := le_of_not_gt (mt (hpatch x hs).mpr hx)
      filter_upwards [cut_nhds_zero hρ.continuous m hz] with y hy
      change cut ρ m y * φ.f y = 0
      rw [hy,Pi.zero_apply,zero_mul]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with y hy
      change cut ρ m y * φ.f y = 0
      rw [hy,Pi.zero_apply,mul_zero]
  unfold partialD
  rw [hh.fderiv_eq]
  simp

private theorem outside (F : Fin d → Space d → ℝ) (g : Space d → ℝ) (s a : ℝ)
    (j : Fin d) (φ : Probe d) {x : Space d} (hx : x ∉ tsupport φ.f) :
    adjusted F g s a j φ.f x = 0 := by
  have hd (i : Fin d) : partialD i φ.f x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir i) h) hx)
  simp only [adjusted,residual,flux,hd,image_eq_zero_of_notMem_tsupport hx,mul_zero,
    zero_mul,Finset.sum_const_zero,sub_zero]

/-- A local lower bound for the normal flux forces an inequality for
every nonnegative ambient test supported in that neighbourhood. -/
theorem Balanced.vertical (h : Balanced Ω F g) (ho : IsOpen Ω)
    (hρ : ContDiff ℝ ∞ ρ) (φ : Probe d)
    (hpatch : ∀ x ∈ tsupport φ.f, x ∈ Ω ↔ 0 < ρ x) (hφ : ∀ x, 0 ≤ φ.f x)
    {s a : ℝ} {j : Fin d}
    (hineq : ∀ x ∈ tsupport φ.f, x ∈ Ω → a * partialD j ρ x ≤ s * flux F ρ x) :
    -a * (∫ x, partialD j φ.f x ∂μ Ω) ≤ 0 := by
  rw [← h.adjusted_integral s a j φ]
  have hi := h.adjusted_integrable s a j φ
  have hm : ∀ x ∈ Ω, adjusted F g s a j φ.f x ≠ 0 → 0 < ρ x := by
    intro x hx hne
    have hs : x ∈ tsupport φ.f := by
      by_contra hh
      exact hne (outside F g s a j φ hh)
    exact (hpatch x hs).mp hx
  apply le_of_tendsto (convergence ho hρ hi hm)
  filter_upwards with m
  calc
    _ ≤ ∫ x, adjusted F g s a j (probeCut φ hρ m).f x ∂μ Ω := by
      apply integral_mono_ae (cut_int hρ hi m) (h.adjusted_integrable s a j _)
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      exact adjusted_cut hρ φ.smooth (hφ x)
        (fun hh => hineq x (subset_closure (show x ∈ support φ.f from hh)) hx) m
    _ = 0 := by rw [h.adjusted_integral,integral_cut_zero hρ φ hpatch,mul_zero]

end Kirchhoff.Weights.Domains.TraceBoundary
