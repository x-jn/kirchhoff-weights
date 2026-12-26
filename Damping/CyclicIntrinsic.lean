module

public import Damping.CyclicCanonical
public import Damping.CyclicUniqueness
public import Damping.CyclicGraphData
public import Damping.Spectral

@[expose] public section

/-!
# Intrinsic frequency measures for nonnegative self-adjoint operators

The moment problem on a single cyclic subspace defines the frequency
measure before any global spectral coordinates have been chosen. This
gives the same measure as every multiplication model of the operator.
-/

noncomputable section
open Set MeasureTheory
open scoped unitInterval ENNReal

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Y] {ν : Measure Y}
  {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω : Y → ℝ} {A : H →ₗ.[𝕜] H}

/-- Frequency measure at a vector, defined directly from the operator. -/
def intrinsicMeasure (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) : Measure ℝ :=
  (Cyclic.compactMeasure (resolvent_positive hA h) (resolvent_contracts hA h) x).map
    (fun t : I => frequency t)

instance intrinsicMeasure_finite (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    IsFiniteMeasure (intrinsicMeasure hA h x) := by
  unfold intrinsicMeasure
  infer_instance

theorem Represents.compactMeasure_eq (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    (scalarMeasure U ω x).map compactFrequency =
      Cyclic.compactMeasure (resolvent_positive hA h) (resolvent_contracts hA h) x :=
  Cyclic.compactMeasure_unique _ _ (hU.compact_moment hA h x)

theorem Represents.intrinsicMeasure_eq (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    intrinsicMeasure hA h x = scalarMeasure U ω x := by
  rw [intrinsicMeasure, ← hU.compactMeasure_eq hA h x, hU.recover_scalarMeasure x]

/-- Compactification introduces no mass at the artificial infinite-frequency
endpoint. The endpoint t = 1, corresponding to the kernel, is untouched. -/
theorem compactMeasure_resolvent_zero (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    Cyclic.compactMeasure (resolvent_positive hA h) (resolvent_contracts hA h) x {0} = 0 := by
  obtain ⟨_, _, _, U, ω, hU⟩ := exists_representation hA h
  have he : compactFrequency ⁻¹' {0} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    have hz : (1 + q^2)⁻¹ = (0 : ℝ) :=
      congrArg (fun t : I => (t : ℝ)) (show compactFrequency q = 0 from hq)
    exact (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg q))).ne' hz
  rw [← hU.compactMeasure_eq hA h x,
    Measure.map_apply compactFrequency_continuous.measurable (measurableSet_singleton _),
    he, measure_empty]

theorem intrinsicMeasure_univ (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    intrinsicMeasure hA h x univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  obtain ⟨_, _, _, U, ω, hU⟩ := exists_representation hA h
  rw [hU.intrinsicMeasure_eq, scalarMeasure_univ U ω x hU.1]

theorem intrinsicMeasure_nonneg_support (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H) :
    intrinsicMeasure hA h x (Iio 0) = 0 := by
  obtain ⟨_, _, _, U, ω, hU⟩ := exists_representation hA h
  rw [hU.intrinsicMeasure_eq, scalarMeasure_eq_dini,
    Dini.spectralMeasure_nonneg_support hU.1 hU.2.1]

/-- The multiplier domain is determined on the original space by the
operator and the Borel symbol. -/
theorem Represents.inDom_iff_intrinsicMeasure (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {f : ℝ → ℝ} (hf : Measurable f) (x : H) :
    InDom U (fun y => f (ω y)) x ↔
      (∫⁻ r, ENNReal.ofReal (f r ^ 2) ∂intrinsicMeasure hA h x) < ⊤ := by
  rw [hU.intrinsicMeasure_eq, inDom_iff_scalarMeasure hU.1 hf]

theorem Represents.inPower_iff_intrinsicMeasure (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (q : ℝ) (x : H) :
    InPower U ω q x ↔
      (∫⁻ r, ENNReal.ofReal ((r ^ (2 * q)) ^ 2) ∂intrinsicMeasure hA h x) < ⊤ := by
  rw [hU.intrinsicMeasure_eq, inPower_iff_scalarMeasure hU.1]

theorem Represents.hasData_iff_intrinsicMeasure (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {ψ : ℝ → ℝ}
    (hψ : MonotoneOn ψ (Ici 1)) (x z : H) :
    HasData ν ω ψ (U x) (U z) ↔
      Dini.spectralMoment (intrinsicMeasure hA h x) 3 ψ +
        Dini.spectralMoment (intrinsicMeasure hA h z) 1 ψ < ⊤ := by
  rw [hU.intrinsicMeasure_eq hA h x, hU.intrinsicMeasure_eq hA h z,
    hasData_iff_scalarMeasure hU.1 hψ]

end Damping.Spectral
