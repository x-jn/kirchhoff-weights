module

public import Damping.DichotomyMoments
public import Damping.CyclicIntrinsic
public import Damping.DiniMeasureProjection

@[expose] public section

/-!
# Data conditions without a choice of spectral coordinates

The intrinsic scalar measures are determined by the resolvent of the
given operator. Their masses are the squared norms of the corresponding
spectral projections. Integrability of the two moments already implies
membership in both fractional domains.
-/

open Set MeasureTheory

namespace Damping.Spectral

variable {𝕜 H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Y] {ν : Measure Y} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {ω g : Y → ℝ}
  {A : H →ₗ.[𝕜] H} {p q : H} {φ m : ℝ → ℝ}

/-- Values outside the solution interval carry no information. -/
theorem Evolution.congr_on {J : Set ℝ} {P Q R S : ℝ → H}
    (hs : Evolution U ω g m J p q P Q) (hP : ∀ t ∈ J, R t = P t)
    (hQ : ∀ t ∈ J, S t = Q t) : Evolution U ω g m J p q R S := by
  obtain ⟨f, v, hf, hv⟩ := hs.modal
  refine ⟨⟨(hP _ hf.start).trans hs.initial.1, (hQ _ hf.start).trans hs.initial.2⟩,
    ⟨hs.cont.1.congr hP, hs.cont.2.congr hQ⟩, ?_, ?_, ⟨f, v, hf, ?_⟩⟩
  · let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
    intro t ht
    rw [hQ _ ht]
    exact (hs.derivative t ht).congr hP (hP _ ht)
  · obtain ⟨X, V, hcX, hcV, hXV⟩ := hs.graphs
    refine ⟨X, V, hcX, hcV, fun t ht => ?_⟩
    rw [hP _ ht, hQ _ ht]
    exact hXV t ht
  · intro t ht
    rw [hP _ ht, hQ _ ht]
    exact hv t ht

variable [CompleteSpace H]

theorem Represents.intrinsicMeasure_projection (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x : H)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∃! z : H, (⇑(U z) =ᵐ[ν] (ω ⁻¹' s).indicator (U x)) ∧
      intrinsicMeasure hA h x s = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [hU.intrinsicMeasure_eq]
  exact Dini.spectralMeasure_existsUnique_projection U x hU.1 hs

/-- In any representation, the intrinsic condition is exactly the graph
domain together with the weighted energy bound at some positive radius. -/
theorem Represents.intrinsic_moments_iff_data (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (hφ : Weight φ) :
    (∃ r > (0 : ℝ),
      Dini.spectralMoment (intrinsicMeasure hA h p) 3 (fun x => r * φ x) +
        Dini.spectralMoment (intrinsicMeasure hA h q) 1 (fun x => r * φ x) < ⊤) ↔
    (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
      ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) (U p) (U q) := by
  rw [hU.intrinsicMeasure_eq hA h p, hU.intrinsicMeasure_eq hA h q]
  exact Dichotomy.represented_moments_iff_data hU hφ

/-- The integral version includes any atom at one. -/
theorem Represents.intrinsic_integrals_iff_data (hU : Represents A U ω)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (hφ : Weight φ) :
    (∃ r > (0 : ℝ),
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x ^ 3)
        ∂intrinsicMeasure hA h p) +
      (∫⁻ x in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (r * φ x) * x)
        ∂intrinsicMeasure hA h q) < ⊤) ↔
    (InPower U ω (3/4) p ∧ InPower U ω (1/4) q) ∧
      ∃ r > (0 : ℝ), IntegrableOn (fun y => ω y * Real.exp (r * φ (ω y)) *
        (ω y ^ 2 * ‖U p y‖ ^ 2 + ‖U q y‖ ^ 2)) {y | 1 ≤ ω y} ν := by
  simpa only [Dini.spectralMoment, pow_one, HasData, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] using hU.intrinsic_moments_iff_data (p := p) (q := q) hA h hφ

end Damping.Spectral
