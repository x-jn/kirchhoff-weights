module

public import Weights.DomainProfile

/-!
# Localization of smooth functions on open Euclidean sets
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {x : Space d}

theorem partialD_congr {f g : Space d → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialD i f =ᶠ[𝓝 x] partialD i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [partialD, partialD, hy]

theorem negLap_congr {f g : Space d → ℝ} (h : f =ᶠ[𝓝 x] g) :
    negLap f x = negLap g x := by
  unfold negLap
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    (partialD_congr (partialD_congr h i) i).eq_of_nhds)

theorem mul_contDiffOn {f g : Space d → ℝ} (ho : IsOpen Ω)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g Ω) (hi : tsupport f ⊆ Ω) :
    ContDiff ℝ ∞ (f * g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds hy))
  have h : f * g =ᶠ[𝓝 y] (0 : Space d → ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (mt (@hi y) hy)] with z hz
    rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hz, zero_mul]
    rfl
  exact contDiffAt_const.congr_of_eventuallyEq h

/-- Every smooth function on an open set agrees locally with one of its tests. -/
theorem exists_local_test (ho : IsOpen Ω) {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hx : x ∈ Ω) : ∃ φ : Test Ω, φ.f =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hi : tsupport (⇑χ) ⊆ Ω := by rw [χ.tsupport_eq]; exact hball
  refine ⟨⟨χ * f, mul_contDiffOn ho χ.contDiff hf hi, χ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans hi⟩, ?_⟩
  filter_upwards [closedBall_mem_nhds x χ.rIn_pos] with y hy
  change χ y * f y = f y
  rw [χ.one_of_mem_closedBall hy, one_mul]

end Kirchhoff.Weights.Domains
