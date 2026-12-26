module

public import Damping.CyclicGraphData
public import Damping.CyclicUniqueness

@[expose] public section

/-!
# Independence of the representation in the data conditions

For a nonnegative self-adjoint operator, domains and admissible radii
depend only on the operator and initial vectors.
-/

noncomputable section
open Set MeasureTheory

namespace Damping.Spectral

variable {𝕜 H Y Z : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {τ : Measure Z}
  {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {V : H ≃ₗᵢ[𝕜] Lp 𝕜 2 τ} {ω : Y → ℝ} {ξ : Z → ℝ}
  {A : H →ₗ.[𝕜] H}

theorem Represents.inDom_iff (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {f : ℝ → ℝ} (hf : Measurable f) (x : H) :
    InDom U (f ∘ ω) x ↔ InDom V (f ∘ ξ) x := by
  change InDom U (fun y => f (ω y)) x ↔ InDom V (fun z => f (ξ z)) x
  rw [inDom_iff_scalarMeasure hU.1 hf, inDom_iff_scalarMeasure hV.1 hf,
    hU.scalarMeasure_eq hV hA h x]

theorem Represents.inPower_iff (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (q : ℝ) (x : H) :
    InPower U ω q x ↔ InPower V ξ q x := by
  rw [inPower_iff_scalarMeasure hU.1, inPower_iff_scalarMeasure hV.1,
    hU.scalarMeasure_eq hV hA h x]

theorem Represents.localDomain_iff (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) (x z : H) :
    Local.InDomain ν ω (U x) (U z) ↔ Local.InDomain τ ξ (V x) (V z) := by
  rw [hU.domain_iff, hV.domain_iff, hU.inPower_iff hV hA h, hU.inPower_iff hV hA h]

theorem Represents.hasData_iff (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {ψ : ℝ → ℝ}
    (hψ : MonotoneOn ψ (Ici 1)) (x z : H) :
    HasData ν ω ψ (U x) (U z) ↔ HasData τ ξ ψ (V x) (V z) := by
  rw [hasData_iff_scalarMeasure hU.1 hψ, hasData_iff_scalarMeasure hV.1 hψ,
    hU.scalarMeasure_eq hV hA h x, hU.scalarMeasure_eq hV hA h z]

/-- Exact equality of the set of admissible radii, including a possible
finite endpoint. -/
theorem Represents.radii_eq (hU : Represents A U ω) (hV : Represents A V ξ)
    (hA : IsSelfAdjoint A) (h : Nonnegative A) {φ : ℝ → ℝ}
    (hφ : MonotoneOn φ (Ici 1)) (x z : H) :
    {r : ℝ | 0 < r ∧ HasData ν ω (fun t => r * φ t) (U x) (U z)} =
      {r : ℝ | 0 < r ∧ HasData τ ξ (fun t => r * φ t) (V x) (V z)} := by
  ext r
  exact and_congr_right fun hr => hU.hasData_iff hV hA h
    (fun _ ht _ ht' hle => mul_le_mul_of_nonneg_left (hφ ht ht' hle) hr.le) x z

end Damping.Spectral
