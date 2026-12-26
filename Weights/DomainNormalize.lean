module

public import Weights.DomainPatchScale
public import Weights.DomainPatchAverage
public import Weights.DomainKernelBounds
public import Weights.DomainEvaluation

/-!
# Normalizing local kernel formulas

The reference datum is any square-integrable function agreeing almost
everywhere with the spatial cutoff. The chart measure may have arbitrary
positive continuous density. Its exact value on the diagonal is unnecessary.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff

variable {d : ℕ} {ν : Measure (Space d)}
  {G : Space d → Space d →L[ℝ] Space d} {ρ : Space d → ℝ}
  {V : Set (Space d)} {a x : Space d} {R : Radial G V a} (P : Patch R)
  {A : Space d × Space d → ℝ} {u : ℕ → Lp ℝ 2 ν} {v : Lp ℝ 2 ν}

theorem avg_cut (A : Space d × Space d → ℝ) (θ : Shape)
    (hv : (v : Space d → ℝ) =ᵐ[ν] ⇑P.cut) (hx : x ∈ P.U) :
    P.avg A θ v x =ᶠ[𝓝[>] 0] fun r => ∫ y, P.kernel A θ r x y ∂ν := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds P.radius_pos)]
    with r hr hr'
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  by_cases h : y ∈ ball a P.cut.rIn
  · rw [hy, show P.cut y = 1 from (P.cut.eventuallyEq_one_of_mem_ball h).eq_of_nhds, mul_one]
  · rw [show P.kernel A θ r x y = 0 from
      (P.kernel_far_local A θ hr (le_of_lt hr') hx h).eq_of_nhds, zero_mul]

theorem avg_cut_pos (ho : IsOpen V) (hc : ContinuousOn ρ V) (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (ha : ContDiffOn ℝ ∞ A R.D) (hn : ∀ z ∈ R.D, 0 < A z)
    (hd : ∀ x, (x,x) ∈ R.D → A (x,x) = 1)
    (hv : (v : Space d → ℝ) =ᵐ[ν] ⇑P.cut) (hx : x ∈ P.U)
    {l : ℝ} (hl : Tendsto (P.avg A Domains.Radial.base v x) (𝓝[>] 0) (𝓝 l)) : 0 < l := by
  obtain ⟨C,B,hC,hB,hK⟩ := P.kernel_estimate ha Domains.Radial.base hx
  obtain ⟨c,hc',hK'⟩ := P.kernel_lower ha hx (hd x (P.inside ⟨P.U_subset hx,P.U_subset hx⟩))
  have hl' := hl.congr' (P.avg_cut A Domains.Radial.base hv hx)
  obtain ⟨ε,hε,hε'⟩ := kernel_mass_eventually_ge ho hc hp hν (P.K_subset (P.U_subset hx))
    (fun r => P.kernel A Domains.Radial.base r x) C B c (1/2) hC hB hc' (by norm_num)
    (by
      filter_upwards [hK,hK',self_mem_nhdsWithin] with r h₁ h₂ hr
      exact ⟨h₁.1,h₁.2.1,h₁.2.2,P.kernel_nonneg (fun z hz => (hn z hz).le) hx hr,h₂⟩)
  exact hε.trans_le (ge_of_tendsto hl' hε')

theorem avg_normalize_ae (ho : IsOpen V) (hc : ContinuousOn ρ V) (hp : ∀ y ∈ V, 0 < ρ y)
    (hν : ν.restrict V = (volume.restrict V).withDensity (fun y => ENNReal.ofReal (ρ y)))
    (ha : ContDiffOn ℝ ∞ A R.D) (θ : Shape)
    (hv : (v : Space d → ℝ) =ᵐ[ν] ⇑P.cut)
    (w : Lp ℝ 2 ν) :
    ∀ᵐ x ∂ν, x ∈ P.U → ∀ p q : ℝ,
      Tendsto (P.avg A θ w x) (𝓝[>] 0) (𝓝 p) →
      Tendsto (P.avg A θ v x) (𝓝[>] 0) (𝓝 q) → 0 < q → p / q = w x := by
  filter_upwards [ae_kernel_error_tendsto ho hc hp hν w] with x hx hx' p q h₁ h₂ hq
  obtain ⟨C,B,hC,hB,hK⟩ := P.kernel_estimate ha θ hx'
  have ht := hx (P.K_subset (P.U_subset hx')) (fun r => P.kernel A θ r x) C B hC hB hK
  have hs := h₁.sub ((h₂.congr' (P.avg_cut A θ hv hx')).mul_const (w x))
  have he := sub_eq_zero.mp (tendsto_nhds_unique hs ht)
  exact (div_eq_iff hq.ne').mpr (he.trans (mul_comm q (w x)))

end Kirchhoff.Weights.Domains.Chart.Patch
