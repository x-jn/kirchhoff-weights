module

public import Damping.Dichotomy
public import Damping.DiniCriterion
public import Damping.DiniDomain
public import Damping.DiniMeasureData
public import Damping.CyclicMeasure
public import Damping.GlobalGraphLift

@[expose] public section

/-!
# Positive direction with scalar spectral measures

Only the moments of the original data are needed. The two fractional
domains follow directly from those moments, including in the presence
of a kernel or of continuous spectrum accumulating at zero.
-/

open Set MeasureTheory

namespace Damping.Dichotomy

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u₀ v₀ : Y → E} {γ φ m : ℝ → ℝ}

/-- Both versions of the data condition are equivalent for input vectors
in the underlying Hilbert space. The same radius works on both sides. -/
theorem moments_iff_data (hφ : Weight φ) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hu : MemLp u₀ 2 ν) (hv : MemLp v₀ 2 ν) :
    (∃ r > (0 : ℝ),
      Dini.spectralMoment (Dini.spectralMeasure ν ω u₀) 3 (fun x => r * φ x) +
        Dini.spectralMoment (Dini.spectralMeasure ν ω v₀) 1 (fun x => r * φ x) < ⊤) ↔
    Local.InDomain ν ω u₀ v₀ ∧
      ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) u₀ v₀ := by
  constructor
  · rintro ⟨r, hr, hM⟩
    have hψ : MonotoneOn (fun x => r * φ x) (Ici 1) :=
      fun _ hx _ hy hxy => mul_le_mul_of_nonneg_left (hφ.1 hx hy hxy) hr.le
    have hdata := (Dini.hasData_iff_spectralMoments hω hu.aestronglyMeasurable
      hv.aestronglyMeasurable hψ).mpr hM
    exact ⟨Dini.domain_of_data hω hω0 hu hv
      (fun x hx => mul_nonneg hr.le (hφ.2 x hx)) hdata, r, hr, hdata⟩
  · rintro ⟨hd, hdata⟩
    exact (Dini.data_at_radius_iff hω hd hφ).mp hdata

theorem l2_of_positive (hpos : PositiveCase ν ω γ φ m u₀ v₀)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hu : MemLp u₀ 2 ν) (hv : MemLp v₀ 2 ν)
    (hdata : ∃ r > (0 : ℝ),
      Dini.spectralMoment (Dini.spectralMeasure ν ω u₀) 3 (fun x => r * φ x) +
        Dini.spectralMoment (Dini.spectralMeasure ν ω v₀) 1 (fun x => r * φ x) < ⊤) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ := by
  obtain ⟨hd, hD⟩ := (moments_iff_data hφ hω hω0 hu hv).mp hdata
  exact hpos hγ hφ ((Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hI)
    hm hω hω0 hd hD

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : H →ₗ.[𝕜] H} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {p q : H}

/-- An exact equivalence in the original Hilbert space. Both the domain
and the weighted data condition refer to the same multiplication model. -/
theorem represented_moments_iff_data (hA : Spectral.Represents A U ω) (hφ : Weight φ) :
    (∃ r > (0 : ℝ),
      Dini.spectralMoment (Spectral.scalarMeasure U ω p) 3 (fun x => r * φ x) +
        Dini.spectralMoment (Spectral.scalarMeasure U ω q) 1 (fun x => r * φ x) < ⊤) ↔
    (Spectral.InPower U ω (3/4) p ∧ Spectral.InPower U ω (1/4) q) ∧
      ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) (U p) (U q) := by
  rw [← hA.domain_iff]
  exact moments_iff_data hφ hA.1 hA.2.1 (Lp.memLp (U p)) (Lp.memLp (U q))

theorem represented_of_positive (hpos : PositiveCase ν ω γ φ m (U p) (U q))
    (hA : Spectral.Represents A U ω)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m)
    (hdata : ∃ r > (0 : ℝ),
      Dini.spectralMoment (Spectral.scalarMeasure U ω p) 3 (fun x => r * φ x) +
        Dini.spectralMoment (Spectral.scalarMeasure U ω q) 1 (fun x => r * φ x) < ⊤) :
    Spectral.Solvable U ω (γ ∘ ω) m p q :=
  hA.lift_unique (l2_of_positive hpos hγ hφ hI hm hA.1 hA.2.1
    (Lp.memLp _) (Lp.memLp _) hdata)

end Damping.Dichotomy
