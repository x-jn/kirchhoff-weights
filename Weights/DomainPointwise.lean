module

public import Weights.DomainLocalCutoff
public import Weights.DomainLaplacian
public import Weights.DomainRepresentative

/-!
# The pointwise equation for smooth interior representatives

Two localizations with the same distributional Laplacian pair equally
with every sufficiently small radial kernel.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains

open MeasureTheory Set Filter Metric Radial
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {b : Boundary} {x : Space d}

/-- For a smooth representative of a vector and a continuous representative of its
operator value, the distributional Laplacian gives the ordinary Laplacian. -/
theorem pointwise_laplacian (ho : IsOpen Ω) {u f : H Ω}
    (h : (u,f) ∈ (laplacian Ω b).graph) {U F : Space d → ℝ}
    (hU : U =ᵐ[μ Ω] u) (hF : F =ᵐ[μ Ω] f) (hs : ContDiffOn ℝ ∞ U Ω)
    (hc : ContinuousOn F Ω) (hx : x ∈ Ω) : negLap U x = F x := by
  obtain ⟨φ, hφ⟩ := exists_local_test ho hs hx
  have hlim := average_tendsto_of_continuousAt base ho φ.laplacian.val φ.laplacian.val_ae.symm hx
    φ.laplacian.smooth.continuous.continuousAt
  have hf := average_tendsto_of_continuousAt base ho f hF hx
    (hc.continuousAt (ho.mem_nhds hx))
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hx) hφ)
  have he : (fun r => average base r x φ.laplacian.val) =ᶠ[𝓝[>] 0]
      (fun r => average base r x f) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have hb := (closedBall_subset_closedBall hr.2.le).trans hball
    let ψ := test base hr.1 (hb.trans inter_subset_left)
    change (∫ y, ψ.f y * φ.laplacian.val y ∂μ Ω) = ∫ y, ψ.f y * f y ∂μ Ω
    rw [← ψ.inner_val, ← ψ.inner_val, distributional_laplacian ho h ψ,
      distributional_laplacian ho (laplacian_test ho b φ) ψ,
      ψ.laplacian.inner_val, ψ.laplacian.inner_val]
    apply integral_congr_ae
    filter_upwards [hU, φ.val_ae] with y hy hval
    by_cases hmem : y ∈ tsupport ψ.laplacian.f
    · have he' : φ.f y = U y := (hb (kernel_support base hr.1 x
        (ψ.tsupport_negLap_subset hmem))).2
      rw [hval, he', hy]
    · rw [image_eq_zero_of_notMem_tsupport hmem, zero_mul, zero_mul]
  have hvalue : φ.laplacian.f x = F x :=
    mul_left_cancel₀ (base_mass_pos d).ne' (tendsto_nhds_unique (hlim.congr' he) hf)
  exact (negLap_congr hφ).symm.trans hvalue

end Kirchhoff.Weights.Domains
