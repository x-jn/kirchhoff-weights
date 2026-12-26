module

public import Weights.TraceBoundaryLimit
public import Weights.TraceBoundaryDetector
import Mathlib.Tactic.Ring

/-!
# Necessity of zero normal flux

A nonzero flux at the chosen point has a strict sign throughout a smaller
one-sided neighbourhood. Comparison there contradicts a nonnegative
test decreasing in the inward vertical direction. The graph used for the
test is independent of the defining function used for the normal.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {F : Fin d → Space d → ℝ}
  {g ρ : Space d → ℝ} {x₀ : Space d}

private theorem strict_sign (ho : IsOpen Ω) (hx : x₀ ∈ frontier Ω)
    (φ : Probe d) {σ : ℝ} {n : Fin d} (hm : ∀ x ∈ Ω, σ * partialD n φ.f x ≤ 0)
    (hs : σ * partialD n φ.f x₀ < 0) :
    0 < -σ * ∫ x, partialD n φ.f x ∂μ Ω := by
  let f := fun x => -σ * partialD n φ.f x
  have hi : Integrable f (μ Ω) := (derivative_integrable Ω φ n).const_mul _
  have hc : Continuous f := continuous_const.mul (φ.der n).smooth.continuous
  have hp : 0 ≤ᵐ[μ Ω] f := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx'
    change 0 ≤ -σ * partialD n φ.f x
    rw [neg_mul]
    exact neg_nonneg.mpr (hm x hx')
  rw [← integral_const_mul]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp he.symm
  have hag := Measure.eqOn_open_of_ae_eq hz ho hc.continuousOn continuous_zero.continuousOn
  have hzero : -σ * partialD n φ.f x₀ = 0 := hag.closure hc continuous_zero hx.1
  rw [neg_mul] at hzero
  exact hs.ne (neg_eq_zero.mp hzero)

private theorem small_multiple (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ c * a < b := by
  have hd : 0 < |a| + 1 := by positivity
  refine ⟨b / (|a| + 1),div_pos hb hd,?_⟩
  exact (mul_lt_mul_of_pos_left ((le_abs_self a).trans_lt (lt_add_one _))
    (div_pos hb hd)).trans_eq (div_mul_cancel₀ _ hd.ne')

/-- Vanishing of the normal flux at a smooth boundary point for a
globally smooth function describing the positive side only locally. -/
theorem Balanced.flux_zero (h : Balanced Ω F g) (ho : IsOpen Ω)
    (hs : SmoothBoundary Ω) (hF : ∀ i, ContinuousOn (F i) (closure Ω))
    (hx : x₀ ∈ frontier Ω) (hρ : ContDiff ℝ ∞ ρ)
    (hp : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < ρ x) :
    flux F ρ x₀ = 0 := by
  by_contra hne
  obtain ⟨n,σ,z,hσ,hz,hv,hΩ⟩ := hs.graph hx
  let s := flux F ρ x₀
  obtain ⟨c,hc,hsmall⟩ := small_multiple (σ * partialD n ρ x₀) (mul_self_pos.mpr hne)
  rw [← mul_assoc] at hsmall
  have hd (i : Fin d) : Continuous (partialD i ρ) :=
    (hρ.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  have hfc : ContinuousOn (flux F ρ) (closure Ω) :=
    continuousOn_finsetSum _ (fun i _ => (hF i).mul (hd i).continuousOn)
  have hl : ContinuousOn (fun x => (c*σ) * partialD n ρ x) (closure Ω) :=
    continuousOn_const.mul (hd n).continuousOn
  have hr : ContinuousOn (fun x => s * flux F ρ x) (closure Ω) := continuousOn_const.mul hfc
  have he := (hl x₀ hx.1).tendsto.eventually_lt (hr x₀ hx.1).tendsto hsmall
  obtain ⟨r,hr',hnear⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨φ,hφ,hn,hm,hst⟩ := graph_probe hx hz hv hσ hΩ (inter_mem hp (ball_mem_nhds x₀ hr'))
  have hb : -(c*σ) * (∫ x, partialD n φ.f x ∂μ Ω) ≤ 0 :=
    h.vertical ho hρ φ (fun _ hy => (hφ hy).1) hn (s := s)
      (fun _ hy hy' => le_of_lt (hnear ⟨(hφ hy).2,subset_closure hy'⟩))
  apply (not_lt_of_ge hb)
  rw [neg_mul_eq_mul_neg,mul_assoc]
  exact mul_pos hc (strict_sign ho hx φ hm hst)

/-- The same statement for an arbitrary local defining function. -/
theorem Balanced.local_flux_zero (h : Balanced Ω F g) (ho : IsOpen Ω)
    (hs : SmoothBoundary Ω) (hF : ∀ i, ContinuousOn (F i) (closure Ω))
    (hx : x₀ ∈ frontier Ω) {W : Set (Space d)} (hw : IsOpen W) (hxw : x₀ ∈ W)
    (hρ : ContDiffOn ℝ ∞ ρ W) (hp : ∀ x ∈ W, x ∈ Ω ↔ 0 < ρ x) :
    flux F ρ x₀ = 0 := by
  obtain ⟨φ,hφ⟩ := exists_local_test hw hρ hxw
  have hloc : ∀ᶠ x in 𝓝 x₀, x ∈ Ω ↔ 0 < φ.f x := by
    filter_upwards [hφ,hw.mem_nhds hxw] with x he hm
    rw [he]
    exact hp x hm
  have hz := h.flux_zero ho hs hF hx φ.smooth hloc
  unfold flux partialD at hz ⊢
  simpa only [hφ.fderiv_eq] using hz

end Kirchhoff.Weights.Domains.TraceBoundary
