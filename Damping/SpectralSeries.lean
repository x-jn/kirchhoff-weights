module

public import Damping.ClustersProjection
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# Disjoint spectral series

After any spectral projection the summands are still orthogonal. Thus
the scalar spectral measure of the sum is the sum of the measures, also
for an arbitrary index set and an arbitrary control measure.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)

theorem projection_commute {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (x : H) :
    projection U ω hω B (projection U ω hω C x) =
      projection U ω hω C (projection U ω hω B x) := by
  apply U.injective
  apply Lp.ext
  filter_upwards [projection_ae U ω hω hB (projection U ω hω C x),
    projection_ae U ω hω hC (projection U ω hω B x), projection_ae U ω hω hB x,
    projection_ae U ω hω hC x] with y hb hc hb' hc'
  by_cases h : ω y ∈ B <;> by_cases h' : ω y ∈ C <;>
    simp [hb, hc, hb', hc', h, h']

theorem projection_of_disjoint {B C : Set ℝ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hd : Disjoint B C) {x : H} (hx : projection U ω hω C x = x) :
    projection U ω hω B x = 0 := by
  apply U.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [projection_ae U ω hω hB x, fixed_ae_zero U ω hω hC hx,
    Lp.coeFn_zero ℝ 2 ν] with y hy hz h0
  rw [hy, h0, Pi.zero_apply]
  by_cases h : ω y ∈ B
  · rw [indicator_of_mem (show y ∈ ω ⁻¹' B from h), hz (disjoint_left.mp hd h)]
  · exact indicator_of_notMem (show y ∉ ω ⁻¹' B from h) _

theorem sq_norm_hasSum {v : ι → H} (hv : Pairwise (fun i j => ⟪v i, v j⟫_ℝ = 0))
    {x : H} (hx : HasSum v x) : HasSum (fun i => ‖v i‖^2) (‖x‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (hx.mapL (innerSL ℝ x)).congr_fun fun i => ?_
  rw [innerSL_apply_apply, real_inner_comm]
  have he : ⟪v i, x⟫_ℝ = ∑' j, ⟪v i, v j⟫_ℝ :=
    (hx.mapL (innerSL ℝ (v i))).tsum_eq.symm
  rw [he, tsum_eq_single i (fun j hj => hv (Ne.symm hj)), real_inner_self_eq_norm_sq]

variable {B : ι → Set ℝ} (hB : ∀ i, MeasurableSet (B i))
  (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
  {v : ι → H} (hv : ∀ i, projection U ω hω (B i) (v i) = v i)
  {x : H} (hx : HasSum v x)

include hB hd hv hx

theorem projection_hasSum (i : ι) : projection U ω hω (B i) x = v i := by
  rw [← (hx.mapL (projection U ω hω (B i))).tsum_eq]
  exact (tsum_eq_single i (fun j hj => projection_of_disjoint U ω hω (hB i) (hB j)
    (hd (Ne.symm hj)) (hv j))).trans (hv i)

theorem spectralMeasure_hasSum :
    spectralMeasure U ω x = Measure.sum (fun i => spectralMeasure U ω (v i)) := by
  ext C hC
  rw [Measure.sum_apply _ hC, spectralMeasure_apply U ω hω hC]
  have hp (i) : projection U ω hω (B i) (projection U ω hω C (v i)) =
      projection U ω hω C (v i) := by
    rw [projection_commute U ω hω (hB i) hC, hv i]
  have hsum := sq_norm_hasSum (fun i j hij =>
    orthogonal_of_disjoint U ω hω (hB i) (hB j) (hd hij) (hp i) (hp j))
    (hx.mapL (projection U ω hω C))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum.summable]
  exact tsum_congr (fun i => (spectralMeasure_apply U ω hω hC (v i)).symm)

end Damping.Clusters
