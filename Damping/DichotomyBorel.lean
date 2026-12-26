module

public import Damping.Dichotomy

@[expose] public section

/-!
# The quasi-analytic case for Borel damping

The zero profile is a regular minorant of every nonnegative damping.
Taking it in the general theorem permits jumps, including a jump at zero.
-/

open Set MeasureTheory

namespace Damping.Dichotomy

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u₀ v₀ : Y → E}
  {Γ φ m : ℝ → ℝ} {r : ℝ}

theorem regular_zero : RegularDamping (fun _ => 0) := by
  refine ⟨monotoneOn_const, fun _ _ => le_rfl, 0, zero_lt_one, ?_⟩
  intro x _ y _ _
  simp

theorem zero_criterion :
    Converges (fun _ => 0) φ ↔ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi (f := fun x => φ x / x ^ 2)
      (μ := volume) (b := (1 : ℝ)) (by finiteness)]
  simp [Converges]

/-- Extend a multiplier given only on the closed nonnegative ray, preserving
the prescribed value at every spectral atom, in particular at zero. -/
theorem measurable_clamped (hΓ : Measurable (fun x : Ici (0 : ℝ) => Γ x)) :
    Measurable (fun x : ℝ => Γ (max 0 x)) := by
  have hm : Measurable (fun x : ℝ => (⟨max 0 x, mem_Ici.mpr (le_max_left _ _)⟩ :
      Ici (0 : ℝ))) :=
    (measurable_const.max measurable_id).subtype_mk
  exact hΓ.comp hm

theorem quasiAnalytic_inputs
    (hΓ : Measurable (fun x : Ici (0 : ℝ) => Γ x)) (hΓ0 : ∀ x ≥ 0, 0 ≤ Γ x)
    (hbound : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, Γ x ≤ G * (1 + x))
    (hφ : Weight φ) (hI : ¬ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1))
    (hr : 0 < r) (hω : Measurable ω) (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : HasData ν ω (fun x => r * φ x) u₀ v₀) :
    ∃ ψ : ℝ → ℝ, GlobalProfiles (fun x => Γ (max 0 x)) (fun _ => 0) ψ ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧ HasData ν ω ψ u₀ v₀ := by
  obtain ⟨G, hG, hGx⟩ := hbound
  refine inputs_of_minorant (measurable_clamped hΓ) (fun x _ => hΓ0 _ (le_max_left 0 x))
    ⟨G, hG, ?_⟩ (fun x _ => hΓ0 _ (le_max_left 0 x)) regular_zero hφ
    (fun h => hI (zero_criterion.mp h)) hr hω hd hdata
  intro x hx
  rw [max_eq_right hx]
  exact hGx x hx

/-- Quasi-analytic data suffice for every nonnegative Borel damping with
at most linear growth. This deduction requires only the general theorem. -/
theorem quasiAnalytic_of_global
    (hglobal : ∀ Γ δ ψ, GlobalProfiles Γ δ ψ → KirchhoffLaw m →
      Measurable ω → (∀ y, 0 ≤ ω y) → Local.InDomain ν ω u₀ v₀ →
      HasData ν ω ψ u₀ v₀ → GloballySolvable ν ω (Γ ∘ ω) m u₀ v₀)
    (hΓ : Measurable (fun x : Ici (0 : ℝ) => Γ x)) (hΓ0 : ∀ x ≥ 0, 0 ≤ Γ x)
    (hbound : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, Γ x ≤ G * (1 + x))
    (hφ : Weight φ) (hI : ¬ IntegrableOn (fun x => φ x / x ^ 2) (Ici 1))
    (hm : KirchhoffLaw m) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y)
    (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : ∃ r > (0 : ℝ), HasData ν ω (fun x => r * φ x) u₀ v₀) :
    GloballySolvable ν ω (Γ ∘ ω) m u₀ v₀ := by
  obtain ⟨r, hr, hD⟩ := hdata
  obtain ⟨ψ, hp, _, hψ⟩ := quasiAnalytic_inputs hΓ hΓ0 hbound hφ hI hr hω hd hD
  have heq : (fun x => Γ (max 0 x)) ∘ ω = Γ ∘ ω := by
    funext y
    simp only [Function.comp_apply, max_eq_right (hω0 y)]
  rw [← heq]
  exact hglobal _ _ ψ hp hm hω hω0 hd hψ

end Damping.Dichotomy
