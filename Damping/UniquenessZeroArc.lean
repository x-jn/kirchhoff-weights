module

public import Damping.UniquenessRecenter

@[expose] public section

/-!
# Zero loss on each undamped finite flight

The parameter ball may contain points with nonzero second coordinate.
The physical probability law is supported on the zero-damping graph.
Consequently the finite energy is constant before any limit is taken.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

theorem zero_damping_ae (hγ : ∀ x ≥ 0, γ x = 0) (i : ι) :
    ∀ᵐ q ∂F.windows.law (F.curve hβ hd) i, q.val.2 = 0 := by
  apply (ae_map_iff (F.curve hβ hd i).continuous.measurable.aemeasurable
    (measurableSet_eq_fun continuous_subtypeVal.snd.measurable measurable_const)).mpr
  apply Eventually.of_forall
  intro x
  have hx := (zero_le_one.trans (F.windows.positive i)).trans x.property.1
  change 2 * Real.sqrt β * γ x.val = 0
  rw [hγ x.val hx, mul_zero]

variable (K : Finset ι) (ρ : ℝ)

theorem zero_dissipation (hγ : ∀ x ≥ 0, γ x = 0)
    (W : partialCurves β γ d r K) :
    dissipation (F.truncatedLaw hβ hd K)
      (phase (centres β γ d K) (fun i => r i.val) ρ) W = 0 := by
  rw [dissipation_integral]
  suffices h : ∀ i : K, (∫ q, (phase (centres β γ d K) (fun i => r i.val) ρ i q).2 *
      (W i q).2 ^ 2 ∂F.truncatedLaw hβ hd K i) = 0 by simp only [h,Finset.sum_const_zero,mul_zero]
  intro i
  apply integral_eq_zero_of_ae
  filter_upwards [F.zero_damping_ae hβ hd hγ i.val] with q hq
  change (q.val.2 * ρ) * (W i q).2 ^ 2 = 0
  rw [hq,zero_mul,zero_mul]

theorem undamped_arc_energy (hγ : ∀ x ≥ 0, γ x = 0) {a b : ℝ} (hab : a ≤ b)
    {W : ℝ → partialCurves β γ d r K}
    (hW : OnArc (F.truncatedLaw hβ hd K) β
      (phase (centres β γ d K) (fun i => r i.val) ρ) W (Icc a b)) :
    energy (F.truncatedLaw hβ hd K) β 0 (W b) =
      energy (F.truncatedLaw hβ hd K) β 0 (W a) := by
  simpa [loss, F.zero_dissipation hβ hd K ρ hγ] using hW.energy_balance hab

end Damping.Clusters.Narrow
