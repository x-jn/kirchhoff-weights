module

public import Damping.ClustersProjection
public import Damping.SpectralModel
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Lifting continuous profiles on a spectral window

The lift sends a function f on a compact interval to the vector with
transform f(ω) Ug. Projection of ω to the interval is used to define the
formula everywhere. If g is supported in the interval this extension has
no effect on the resulting multiplier.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Filter Set
open scoped ENNReal

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (hω : Measurable ω)
  (g : H) {a b : ℝ} (hab : a ≤ b)

include hω in
theorem packet_memLp (f : C(↥(Icc a b), ℝ)) :
    MemLp (fun y => f (projIcc a b hab (ω y)) * U g y) 2 ν := by
  apply (Lp.memLp (U g)).of_le_mul (c := ‖f‖)
  · exact ((f.continuous.comp continuous_projIcc).measurable.comp hω).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

def packet (f : C(↥(Icc a b), ℝ)) : H :=
  U.symm ((packet_memLp U ω hω g hab f).toLp _)

theorem packet_ae (f : C(↥(Icc a b), ℝ)) :
    ∀ᵐ y ∂ν, U (packet U ω hω g hab f) y = f (projIcc a b hab (ω y)) * U g y := by
  rw [packet, U.apply_symm_apply]
  exact MemLp.coeFn_toLp _

def packetLinear : C(↥(Icc a b), ℝ) →ₗ[ℝ] H where
  toFun := packet U ω hω g hab
  map_add' f k := by
    apply U.injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [packet_ae U ω hω g hab (f+k), packet_ae U ω hω g hab f,
      packet_ae U ω hω g hab k, Lp.coeFn_add (U (packet U ω hω g hab f))
      (U (packet U ω hω g hab k))] with y h1 h2 h3 h4
    rw [h4, Pi.add_apply, h1, h2, h3, add_apply, add_mul]
  map_smul' c f := by
    apply U.injective
    rw [RingHom.id_apply, map_smul]
    apply Lp.ext
    filter_upwards [packet_ae U ω hω g hab (c • f), packet_ae U ω hω g hab f,
      Lp.coeFn_smul c (U (packet U ω hω g hab f))] with y h1 h2 h3
    rw [h3, Pi.smul_apply, h1, h2, smul_apply, smul_mul_assoc]

theorem packet_bound (f : C(↥(Icc a b), ℝ)) :
    ‖packet U ω hω g hab f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [← U.norm_map, ← U.norm_map g, mul_comm, ← norm_smul_of_nonneg (norm_nonneg f)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [packet_ae U ω hω g hab f, Lp.coeFn_smul ‖f‖ (U g)] with y hy hz
  rw [hz, Pi.smul_apply, hy, norm_mul, norm_smul_of_nonneg (norm_nonneg f)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

/-- The profile lift is a contraction when g is a unit vector.
Supremum norm on the whole interval does not require full spectral support. -/
def packetCLM : C(↥(Icc a b), ℝ) →L[ℝ] H :=
  (packetLinear U ω hω g hab).mkContinuous ‖g‖ (packet_bound U ω hω g hab)

theorem packetCLM_ae (f : C(↥(Icc a b), ℝ)) :
    ∀ᵐ y ∂ν, U (packetCLM U ω hω g hab f) y = f (projIcc a b hab (ω y)) * U g y :=
  packet_ae U ω hω g hab f

theorem packetCLM_bound (f : C(↥(Icc a b), ℝ)) :
    ‖packetCLM U ω hω g hab f‖ ≤ ‖g‖ * ‖f‖ :=
  packet_bound U ω hω g hab f

theorem packetCLM_const (x : ℝ) :
    packetCLM U ω hω g hab (ContinuousMap.const _ x) = x • g := by
  apply U.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [packetCLM_ae U ω hω g hab (ContinuousMap.const _ x),
    Lp.coeFn_smul x (U g)] with y hy hz
  rw [hy, hz]
  rfl

theorem packetCLM_error (hg : ‖g‖ = 1) (f : C(↥(Icc a b), ℝ)) (x : ℝ) :
    ‖packetCLM U ω hω g hab (ContinuousMap.const _ x + f) - x • g‖ ≤ ‖f‖ := by
  rw [map_add, packetCLM_const, add_sub_cancel_left]
  simpa only [hg, one_mul] using packetCLM_bound U ω hω g hab f

theorem projection_packetCLM {B : Set ℝ} (hB : MeasurableSet B)
    (hg : projection U ω hω B g = g) (f : C(↥(Icc a b), ℝ)) :
    projection U ω hω B (packetCLM U ω hω g hab f) = packetCLM U ω hω g hab f := by
  apply U.injective
  apply Lp.ext
  filter_upwards [packetCLM_ae U ω hω g hab f, projection_ae U ω hω hB
    (packetCLM U ω hω g hab f), fixed_ae_zero U ω hω hB hg] with y hy hz hw
  rw [hz]
  by_cases h : ω y ∈ B
  · exact indicator_of_mem (show y ∈ ω ⁻¹' B from h) _
  · rw [indicator_of_notMem (show y ∉ ω ⁻¹' B from h), hy, hw h, mul_zero]

/-- Every multiplier with a continuous restriction to the window acts
by pointwise multiplication on its continuous profiles. -/
theorem packetCLM_multiplies (hg : projection U ω hω (Icc a b) g = g)
    {w : ℝ → ℝ} {k : C(↥(Icc a b), ℝ)} (hk : ∀ t, k t = w t)
    (f : C(↥(Icc a b), ℝ)) :
    Spectral.Multiplies U (fun y => w (ω y)) (packetCLM U ω hω g hab f)
      (packetCLM U ω hω g hab (k * f)) := by
  filter_upwards [packetCLM_ae U ω hω g hab f, packetCLM_ae U ω hω g hab (k*f),
    fixed_ae_zero U ω hω measurableSet_Icc hg] with y hy hz hw
  rw [hy, hz, mul_apply, smul_eq_mul]
  by_cases h : ω y ∈ Icc a b
  · rw [projIcc_of_mem hab h, hk, mul_assoc]
  · rw [hw h, mul_zero, mul_zero, mul_zero]

end Damping.Clusters
