module

public import Damping.DichotomyBorel
public import Damping.DiniCriterion

@[expose] public section

/-!
# Regular high-frequency lower bounds on Borel damping

Neither monotonicity nor a power bound is needed for the actual damping
beyond its linear growth bound. The integral uses only the lower profile
on the high spectrum. Its extension below one has no spectral role.
-/

open Set MeasureTheory

namespace Damping.Dichotomy

variable {Γ δ φ : ℝ → ℝ} {θ : ℝ}

theorem regular_high_clamped (hδ : Weight δ) (hθ : θ < 1)
    (hq : MonotoneOn (fun x : ℝ => x ^ θ / (1 + δ x)) (Ici 1)) :
    RegularDamping (fun x => δ (max 1 x)) := by
  refine ⟨fun _ _ _ _ hxy => hδ.1 (mem_Ici.mpr (le_max_left _ _))
    (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl hxy),
    fun _ _ => hδ.2 _ (le_max_left _ _), θ, hθ, ?_⟩
  intro x hx y hy hxy
  dsimp only
  rw [max_eq_right (mem_Ici.mp hx), max_eq_right (mem_Ici.mp hy)]
  exact hq hx hy hxy

theorem criterion_high_clamped :
    Waits.criterion (fun x => δ (max 1 x)) φ = Waits.criterion δ φ := by
  unfold Waits.criterion
  refine setLIntegral_congr_fun measurableSet_Ici ?_
  intro x hx
  dsimp only
  rw [max_eq_right (mem_Ici.mp hx)]

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure Y} {ω : Y → ℝ} {u₀ v₀ : Y → E} {r : ℝ}

/-- High-frequency comparison suffices, even if the actual damping jumps
at zero or the data weight has jumps at atoms of the spectral measure. -/
theorem borel_inputs_of_minorant
    (hΓ : Measurable (fun x : Ici (0 : ℝ) => Γ x)) (hΓ0 : ∀ x ≥ 0, 0 ≤ Γ x)
    (hbound : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, Γ x ≤ G * (1 + x))
    (hδ : Weight δ) (hθ : θ < 1)
    (hq : MonotoneOn (fun x : ℝ => x ^ θ / (1 + δ x)) (Ici 1))
    (hle : ∀ x ≥ 1, δ x ≤ Γ x)
    (hφ : Weight φ) (hI : Waits.criterion δ φ = ⊤)
    (hr : 0 < r) (hω : Measurable ω) (hd : Local.InDomain ν ω u₀ v₀)
    (hdata : HasData ν ω (fun x => r * φ x) u₀ v₀) :
    ∃ ψ : ℝ → ℝ, GlobalProfiles (fun x => Γ (max 0 x)) (fun x => δ (max 1 x)) ψ ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧ HasData ν ω ψ u₀ v₀ := by
  have hreg := regular_high_clamped hδ hθ hq
  have hdiv := (Waits.infinite_iff hreg.1 hreg.2.1 hφ.1 hφ.2).mpr
    (criterion_high_clamped.trans hI)
  obtain ⟨G, hG, hGx⟩ := hbound
  refine inputs_of_minorant (measurable_clamped hΓ) (fun x _ => hΓ0 _ (le_max_left 0 x))
    ⟨G, hG, ?_⟩ ?_ hreg hφ hdiv hr hω hd hdata
  · intro x hx
    rw [max_eq_right hx]
    exact hGx x hx
  · intro x hx
    rw [max_eq_right hx, max_eq_right (zero_le_one.trans hx)]
    exact hle x hx

end Damping.Dichotomy
