module

public import Damping.CyclicIntrinsic
public import Damping.DiniMeasureProjection
public import Weights.WaitGevrey

@[expose] public section

/-!
# From packet moments to operator domains

The measure of the two vectors is expressed intrinsically through the
nonnegative self-adjoint operator. The conclusions for powers and
exponential multipliers are in the actual graph domains. All radii and
orders in the Gevrey conclusion use the same two vectors.
-/

noncomputable section
namespace Damping.Sparse

open Set MeasureTheory Filter Damping.Clusters Damping.Spectral
open Kirchhoff.Weights.Examples
open scoped ENNReal

variable {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {B : E →ₗ.[ℝ] E} {x u v : E} {φ : ℝ → ℝ}

theorem intrinsic_of_packets [CompleteSpace E] (hU : Represents B U ω)
    (hB : IsSelfAdjoint B) (h : Nonnegative B) (x : E) :
    intrinsicMeasure hB h x = spectralMeasure U ω x := by
  rw [hU.intrinsicMeasure_eq, scalarMeasure_eq_dini, Dini.spectralMeasure_eq_clusters]

theorem powers_of_moments (hω : Measurable ω) (hφ : Weight φ)
    (hx : projection U ω hω (Ici 1) x = x)
    (hm : ∀ q : ℝ, 0 < q → (∫⁻ w, ENNReal.ofReal (Real.exp (φ w) * w ^ q)
      ∂spectralMeasure U ω x) < ∞) :
    ∀ p : ℝ, 0 ≤ p → InPower U ω p x := by
  intro p hp
  rw [inPower_iff_scalarMeasure hω,scalarMeasure_eq_dini,Dini.spectralMeasure_eq_clusters]
  refine lt_of_le_of_lt ?_ (hm (4*p+1) (by positivity))
  refine lintegral_mono_ae ?_
  filter_upwards [spectralMeasure_support U ω hω measurableSet_Ici hx] with w hw
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_mul_natCast hw₀, show 2 * p * (↑(2:ℕ) : ℝ) = 4 * p by ring]
  exact (Real.rpow_le_rpow_of_exponent_le hw (le_add_of_nonneg_right zero_le_one)).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg hw₀ _) (Real.one_le_exp (hφ.2 w hw)))

theorem pair_powers_of_moments (hω : Measurable ω) (hφ : Weight φ)
    (hu : projection U ω hω (Ici 1) u = u) (hv : projection U ω hω (Ici 1) v = v)
    (hm : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * φ w) * w ^ q)
        ∂(spectralMeasure U ω u + spectralMeasure U ω v)) < ∞) :
    ∀ p : ℝ, 0 ≤ p → InPower U ω p u ∧ InPower U ω p v := by
  have h := hm 1 one_pos
  simp only [one_mul, lintegral_add_measure, ENNReal.add_lt_top] at h
  exact fun p hp => ⟨powers_of_moments hω hφ hu (fun q hq => (h q hq).1) p hp,
    powers_of_moments hω hφ hv (fun q hq => (h q hq).2) p hp⟩

/-- The moment at power and radius one suffices for every multiplier
exp(r A^(1/(2s))) in the non-quasi-analytic Gevrey range. -/
theorem gevrey_of_moment (hω : Measurable ω)
    (hx : projection U ω hω (Ici 1) x = x)
    (hm : (∫⁻ w, ENNReal.ofReal (Real.exp (logPower 2 w) * w)
      ∂spectralMeasure U ω x) < ∞) :
    ∀ s r : ℝ, 1 < s → 0 < r → InDom U (fun y => Real.exp (r * ω y ^ (1/s))) x := by
  intro s r hs hr
  have hp : Measurable (fun t : ℝ => t ^ (1/s)) := measurable_id.pow_const (1/s)
  have hf : Measurable (fun t : ℝ => Real.exp (r * t ^ (1/s))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hp)
  apply (inDom_iff_scalarMeasure hω hf x).mpr
  rw [scalarMeasure_eq_dini,Dini.spectralMeasure_eq_clusters]
  have heq := Measure.restrict_eq_self_of_ae_mem
    (spectralMeasure_support U ω hω measurableSet_Ici hx)
  have hg := Kirchhoff.Weights.gevrey_spectral_integral
    (ν := spectralMeasure U ω x) (by rw [heq]; exact hm) hs hr
  rw [heq] at hg
  simpa only [sq (Real.exp _), ← Real.exp_add, ← two_mul, mul_assoc] using hg

theorem pair_gevrey_of_moments (hω : Measurable ω)
    (hu : projection U ω hω (Ici 1) u = u) (hv : projection U ω hω (Ici 1) v = v)
    (hm : ∀ Θ : ℝ, 0 < Θ → ∀ q : ℝ, 0 < q →
      (∫⁻ w, ENNReal.ofReal (Real.exp (Θ * logPower 2 w) * w ^ q)
        ∂(spectralMeasure U ω u + spectralMeasure U ω v)) < ∞) :
    ∀ s r : ℝ, 1 < s → 0 < r →
      InDom U (fun y => Real.exp (r * ω y ^ (1/s))) u ∧
      InDom U (fun y => Real.exp (r * ω y ^ (1/s))) v := by
  have h := hm 1 one_pos 1 one_pos
  simp only [one_mul, Real.rpow_one, lintegral_add_measure, ENNReal.add_lt_top] at h
  exact fun s r hs hr => ⟨gevrey_of_moment hω hu h.1 s r hs hr,
    gevrey_of_moment hω hv h.2 s r hs hr⟩

end Damping.Sparse
