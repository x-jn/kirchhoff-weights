module

public import Damping.DiniApply
public import Damping.DiniData
public import Damping.Statement

@[expose] public section

/-!
# The positive direction from the general global theorem

The spectral multiplier is evaluated at nonnegative frequencies, including
zero. Outside that ray we use a Borel extension only for the application of
the general theorem. The given weight can jump at spectral atoms.
-/

open Set MeasureTheory

namespace Damping.Dichotomy

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u₀ v₀ : Y → E}
  {Γ γ φ m : ℝ → ℝ} {r : ℝ}

/-- The minorant is compared with the actual damping only on the high
spectrum. Its growth hypothesis is never imposed on the actual damping. -/
theorem inputs_of_minorant
    (hΓ : Measurable Γ) (hΓ0 : ∀ x ≥ 0, 0 ≤ Γ x)
    (hbound : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, Γ x ≤ G * (1 + x))
    (hle : ∀ x ≥ 1, γ x ≤ Γ x)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hI : ¬ Converges γ φ)
    (hr : 0 < r) (hω : Measurable ω) (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : HasData ν ω (fun x => r * φ x) u₀ v₀) :
    ∃ ψ : ℝ → ℝ, GlobalProfiles Γ γ ψ ∧ (∀ x ≥ 1, ψ x ≤ r * φ x) ∧
      HasData ν ω ψ u₀ v₀ := by
  obtain ⟨hg, hg0, θ, hθ, hquot⟩ := hγ
  have hm : MonotoneOn γ (Ici 1) := hg.mono (Ici_subset_Ici.mpr zero_le_one)
  have hp : ∀ x ≥ 1, 0 ≤ γ x := fun x hx => hg0 x (zero_le_one.trans hx)
  obtain ⟨ψ, hcont, hmono, hpos, hψ, hD, hdiv⟩ :=
    Dini.exists_weighted_minorant hm hp hθ hquot hφ.1 hφ.2 hI hr hω
      (Dini.measurable_pair hω hd) hdata
  exact ⟨ψ, ⟨hΓ, hΓ0, hbound, ⟨hm, hp⟩, Dini.damping_continuous hm hp hθ hquot,
    hle, ⟨hmono.monotoneOn _, fun x _ => hpos x⟩, hcont.continuousOn, hdiv⟩, hψ, hD⟩

/-- The high-frequency profiles and data required in the general theorem.
No hypotheses on the values of the original damping at negative arguments
or on the values of the weight below one occur. -/
theorem inputs (hγ : RegularDamping γ) (hφ : Weight φ) (hI : ¬ Converges γ φ)
    (hr : 0 < r) (hω : Measurable ω) (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : HasData ν ω (fun x => r * φ x) u₀ v₀) :
    ∃ ψ : ℝ → ℝ, GlobalProfiles (fun x => γ (max 0 x)) γ ψ ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧ HasData ν ω ψ u₀ v₀ := by
  obtain ⟨θ, hθ, hquot⟩ := hγ.2.2
  have hb := Dini.damping_linear_bound hγ.1 hγ.2.1 hθ hquot
  refine inputs_of_minorant (Dini.measurable_extension hγ.1) ?_ ?_ ?_ hγ hφ hI hr hω hd hdata
  · exact fun x _ => hγ.2.1 _ (le_max_left 0 x)
  · refine ⟨1 + γ 1, add_nonneg zero_le_one (hγ.2.1 _ zero_le_one), fun x hx => ?_⟩
    rw [max_eq_right hx]
    exact hb x hx
  · intro x hx
    rw [max_eq_right (zero_le_one.trans hx)]

/-- Applying the general theorem once gives the positive direction at
every radius for which the data bound holds. -/
theorem positive_of_global
    (hglobal : ∀ Γ δ ψ, GlobalProfiles Γ δ ψ → KirchhoffLaw m →
      Measurable ω → (∀ y, 0 ≤ ω y) → Local.InDomain ν ω u₀ v₀ →
      HasData ν ω ψ u₀ v₀ → GloballySolvable ν ω (Γ ∘ ω) m u₀ v₀) :
    PositiveCase ν ω γ φ m u₀ v₀ := by
  rintro hγ hφ hI hm hω hω0 hd ⟨r, hr, hdata⟩
  obtain ⟨ψ, hp, _, hψ⟩ := inputs hγ hφ hI hr hω hd hdata
  have heq : (fun x => γ (max 0 x)) ∘ ω = γ ∘ ω := by
    funext y
    simp only [Function.comp_apply, max_eq_right (hω0 y)]
  rw [← heq]
  exact hglobal _ γ ψ hp hm hω hω0 hd hψ

end Damping.Dichotomy
