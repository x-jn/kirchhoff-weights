module

public import Damping.SpectralPacketMeasure
public import Weights.ClusterMoments

@[expose] public section

/-!
# Continuous observation of a spectral window

A profile on a compact space is evaluated along the actual continuous
parameter curve of the frequency. The probability measure on the compact
space is pushed forward along the same curve. This identifies the real
Hilbert space norm with the cluster moment used in the reconstruction.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set Kirchhoff.Weights
open scoped ENNReal

variable {Y H Ω : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
  (g : H) {a b : ℝ} (hab : a ≤ b)
  [TopologicalSpace Ω] [CompactSpace Ω] (κ : C(↥(Icc a b), Ω))

def curveCLM : C(Ω, ℝ) →L[ℝ] H :=
  (packetCLM U ω hω g hab).comp (ContinuousMap.compCLM ℝ ℝ κ)

omit [CompactSpace Ω] in
theorem curveCLM_apply (f : C(Ω, ℝ)) :
    curveCLM U ω hω g hab κ f = packetCLM U ω hω g hab (f.comp κ) := rfl

omit [CompactSpace Ω] in
theorem curveCLM_ae (f : C(Ω, ℝ)) :
    ∀ᵐ y ∂ν, U (curveCLM U ω hω g hab κ f) y =
      f (κ (projIcc a b hab (ω y))) * U g y :=
  packetCLM_ae U ω hω g hab (f.comp κ)

theorem curveCLM_bound (hg : ‖g‖ = 1) (f : C(Ω, ℝ)) :
    ‖curveCLM U ω hω g hab κ f‖ ≤ ‖f‖ := by
  rw [curveCLM_apply]
  refine (packetCLM_bound U ω hω g hab _).trans ?_
  rw [hg, one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => f.norm_coe_le_norm (κ t)

omit [CompactSpace Ω] in
theorem curveCLM_const (x : ℝ) :
    curveCLM U ω hω g hab κ (ContinuousMap.const _ x) = x • g :=
  packetCLM_const U ω hω g hab x

theorem curveCLM_error (hg : ‖g‖ = 1) (f : C(Ω, ℝ)) (x : ℝ) :
    ‖curveCLM U ω hω g hab κ (ContinuousMap.const _ x + f) - x • g‖ ≤ ‖f‖ := by
  rw [map_add, curveCLM_const, add_sub_cancel_left]
  exact curveCLM_bound U ω hω g hab κ hg f

omit [CompactSpace Ω] in
theorem projection_curveCLM {B : Set ℝ} (hB : MeasurableSet B)
    (hg : projection U ω hω B g = g) (f : C(Ω, ℝ)) :
    projection U ω hω B (curveCLM U ω hω g hab κ f) = curveCLM U ω hω g hab κ f :=
  projection_packetCLM U ω hω g hab hB hg (f.comp κ)

omit [CompactSpace Ω] in
/-- Only the restriction of the multiplier along the parameter curve is needed. -/
theorem curveCLM_multiplies (hg : projection U ω hω (Icc a b) g = g)
    {w : ℝ → ℝ} {k : C(Ω, ℝ)} (hk : ∀ t, k (κ t) = w t)
    (f : C(Ω, ℝ)) :
    Spectral.Multiplies U (fun y => w (ω y)) (curveCLM U ω hω g hab κ f)
      (curveCLM U ω hω g hab κ (k * f)) :=
  packetCLM_multiplies U ω hω g hab hg (w := w) (k := k.comp κ) hk (f.comp κ)

variable [MeasurableSpace Ω] [BorelSpace Ω]

/-- The actual distribution of the observed spectral coordinate. -/
def curveMeasure : Measure Ω := (packetMeasure U ω g hab).map κ

omit [CompactSpace Ω] in
include hω in
theorem curveMeasure_probability (hg : ‖g‖ = 1) :
    IsProbabilityMeasure (curveMeasure U ω g hab κ) := by
  have _ := packetMeasure_probability U ω hω g hab hg
  constructor
  rw [curveMeasure, Measure.map_apply κ.continuous.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

omit [CompactSpace Ω] in
theorem curveCLM_norm_sq (f : C(Ω, ℝ)) :
    ‖curveCLM U ω hω g hab κ f‖ ^ 2 = ∫ s, (f s)^2 ∂curveMeasure U ω g hab κ := by
  have hf : Continuous (fun x => (f x)^2) := f.continuous.pow 2
  rw [curveCLM_apply, packetCLM_norm_sq, curveMeasure,
    integral_map_of_stronglyMeasurable κ.continuous.measurable hf.stronglyMeasurable]
  rfl

theorem curveCLM_moment [IsProbabilityMeasure (curveMeasure U ω g hab κ)]
    (x : ℝ) (f : C(Ω, ℝ)) :
    ‖curveCLM U ω hω g hab κ (ContinuousMap.const _ x + f)‖ ^ 2 =
      Cluster.moment (curveMeasure U ω g hab κ) x f := by
  rw [curveCLM_norm_sq, Cluster.moment_integral]
  rfl

end Damping.Clusters
