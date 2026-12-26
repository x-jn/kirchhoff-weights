module

public import Damping.DichotomyMinorant
public import Damping.DichotomyBounded
public import Damping.DichotomyMoments
public import Damping.Global

@[expose] public section

/-!
# Divergence implies global solvability in a spectral realization

The multiplier at zero is retained. No lower bound on the damping or
on the frequencies is needed for these results.
-/

open Set MeasureTheory

namespace Damping

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {ν : Measure Y} {ω : Y → ℝ} {u₀ v₀ : Y → E} {γ φ m : ℝ → ℝ}

theorem dichotomy_positive : PositiveCase ν ω γ φ m u₀ v₀ :=
  Dichotomy.positive_of_global (fun _ _ _ => global_of_profiles)

/-- Direct form of the positive direction with the extended nonnegative
integral and the exact spectral moments in both components of the data. -/
theorem global_of_divergent_integral (hγ : RegularDamping γ) (hφ : Weight φ)
    (hI : Waits.criterion γ φ = ⊤) (hm : KirchhoffLaw m)
    (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : ∃ r > (0 : ℝ), IntegrableOn (fun y => ω y * Real.exp (r * φ (ω y)) *
      ((ω y) ^ 2 * ‖u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)) {y | 1 ≤ ω y} ν) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ := by
  obtain ⟨r, hr, hD⟩ := hdata
  have hi : ¬ Converges γ φ := (Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hI
  exact dichotomy_positive hγ hφ hi hm hω hω0 hd
    ⟨r, hr, (Dini.data_norm_iff (ψ := fun x => r * φ x)).mp hD⟩

/-- The positive direction with scalar spectral measures of the two data. -/
theorem global_of_spectral_integrals (hγ : RegularDamping γ) (hφ : Weight φ)
    (hI : Waits.criterion γ φ = ⊤) (hm : KirchhoffLaw m)
    (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : ∃ r > (0 : ℝ),
      Dini.spectralMoment (Dini.spectralMeasure ν ω u₀) 3 (fun x => r * φ x) +
        Dini.spectralMoment (Dini.spectralMeasure ν ω v₀) 1 (fun x => r * φ x) < ⊤) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ :=
  dichotomy_positive hγ hφ ((Waits.infinite_iff hγ.1 hγ.2.1 hφ.1 hφ.2).mpr hI)
    hm hω hω0 hd ((Dini.data_at_radius_iff hω hd hφ).mpr hdata)

/-- The moments alone suffice for input vectors in the ambient space. -/
theorem global_of_l2_spectral_integrals (hγ : RegularDamping γ) (hφ : Weight φ)
    (hI : Waits.criterion γ φ = ⊤) (hm : KirchhoffLaw m)
    (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y) (hu : MemLp u₀ 2 ν) (hv : MemLp v₀ 2 ν)
    (hdata : ∃ r > (0 : ℝ),
      Dini.spectralMoment (Dini.spectralMeasure ν ω u₀) 3 (fun x => r * φ x) +
        Dini.spectralMoment (Dini.spectralMeasure ν ω v₀) 1 (fun x => r * φ x) < ⊤) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ :=
  Dichotomy.l2_of_positive dichotomy_positive hγ hφ hI hm hω hω0 hu hv hdata

/-- An ordinary integral test on a lower bound of the damping. No low
frequency condition on the lower bound is needed. -/
theorem global_of_regular_minorant {δ : ℝ → ℝ} {θ : ℝ}
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hbound : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1 + x))
    (hδ : Weight δ) (hθ : θ < 1)
    (hq : MonotoneOn (fun x : ℝ => x ^ θ / (1 + δ x)) (Ici 1))
    (hle : ∀ x ≥ 1, δ x ≤ γ x) (hφ : Weight φ) (hI : Waits.criterion δ φ = ⊤)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) u₀ v₀) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ := by
  obtain ⟨r, hr, hD⟩ := hdata
  obtain ⟨ψ, hp, _, hψ⟩ := Dichotomy.borel_inputs_of_minorant hγ hγ0 hbound hδ hθ hq
    hle hφ hI hr hω hd hD
  have heq : (fun x => γ (max 0 x)) ∘ ω = γ ∘ ω := by
    funext y
    simp only [Function.comp_apply, max_eq_right (hω0 y)]
  rw [← heq]
  exact global_of_profiles hp hm hω hω0 hd hψ

/-- In particular the zero-damping test suffices for every nonnegative
Borel damping with at most linear growth. -/
theorem global_of_quasiAnalytic_weight
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hbound : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1 + x))
    (hφ : Weight φ) (hI : ¬ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1))
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) u₀ v₀) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ :=
  Dichotomy.quasiAnalytic_of_global (fun _ _ _ => global_of_profiles)
    hγ hγ0 hbound hφ hI hm hω hω0 hd hdata

/-- A bounded, nonnegative Borel law has the same sufficient threshold
as a constant one, even if it oscillates on the high spectrum. -/
theorem global_of_bounded_damping {B : ℝ}
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hγ0 : ∀ x ≥ 0, 0 ≤ γ x)
    (hb : ∀ x ≥ 0, γ x ≤ B)
    (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) u₀ v₀) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ := by
  have hB := (hγ0 0 le_rfl).trans (hb 0 le_rfl)
  have hq := Dichotomy.bounded_criterion_iff_of_nonneg
    (fun x hx => hγ0 x (zero_le_one.trans hx))
    (fun x hx => hb x (zero_le_one.trans hx)) hφ
  refine global_of_quasiAnalytic_weight hγ hγ0 ⟨B, hB, ?_⟩ hφ
    (fun hi => (not_lt_of_ge hI.ge) (hq.mpr hi)) hm hω hω0 hd hdata
  exact fun x hx => (hb x hx).trans (le_mul_of_one_le_right hB (le_add_of_nonneg_right hx))

namespace Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : H →ₗ.[𝕜] H} {U : H ≃ₗᵢ[𝕜] Lp 𝕜 2 ν} {p q : H}

/-- Positive direction in the represented Hilbert space. The data
hypothesis uses only the scalar spectral measures of the two vectors. -/
theorem Represents.solvable_of_divergent_integral (hA : Represents A U ω)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : Waits.criterion γ φ = ⊤)
    (hm : KirchhoffLaw m)
    (hdata : ∃ r > (0 : ℝ),
      Dini.spectralMoment (scalarMeasure U ω p) 3 (fun x => r * φ x) +
        Dini.spectralMoment (scalarMeasure U ω q) 1 (fun x => r * φ x) < ⊤) :
    Solvable U ω (γ ∘ ω) m p q :=
  Dichotomy.represented_of_positive dichotomy_positive hA hγ hφ hI hm hdata

end Spectral

end Damping
