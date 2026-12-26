module

public import Damping.DiniApply
public import Damping.GlobalCriterion
public import Damping.WaitsCriterion

@[expose] public section

/-!
# The monotone threshold and the general criterion

Both tests are stated as extended nonnegative integrals on the closed ray.
At points where the given weight jumps the proof uses one-sided averages.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {γ φ : ℝ → ℝ} {r : ℝ}

/-- Arbitrary point values of a monotone weight at its jumps are permitted.
No Stieltjes convention for discontinuous integrators is needed. -/
theorem lower_sums_iff_top
    (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r) :
    Osgood.Diverges (fun x => r * φ x + γ x) (Osgood.running γ) ↔
      Waits.criterion γ φ = ⊤ := by
  obtain ⟨hm, hp, θ, hθ, hq⟩ := hγ
  exact (diverges_running_iff (hm.mono (Ici_subset_Ici.mpr zero_le_one))
      (fun x hx => hp x (zero_le_one.trans hx)) hθ hq hφ.1 hφ.2 hr).trans
    (Waits.infinite_iff hm hp hφ.1 hφ.2)

/-- The two integrals diverge together when the original profiles are
continuous on the high-frequency ray. -/
theorem stieltjes_top_iff
    (hγ : RegularDamping γ) (hφ : Weight φ) (hr : 0 < r)
    (hW : MonotoneOn (fun x => r * φ x + γ x) (Ici 1))
    (hc : ContinuousOn (fun x => r * φ x + γ x) (Ici 1)) :
    Osgood.stieltjesIntegral γ hW hc = ⊤ ↔ Waits.criterion γ φ = ⊤ :=
  (Osgood.diverges_iff_stieltjes_top (fun x hx => hγ.2.1 x (zero_le_one.trans hx))
    (hγ.1.mono (Ici_subset_Ici.mpr zero_le_one)) hW hc).symm.trans
      (lower_sums_iff_top hγ hφ hr)

/-- At any positive radius one continuous minorant works for both tests.
The bound by the initial profile is pointwise on the closed high spectrum. -/
theorem minorant_of_top (hγ : RegularDamping γ) (hφ : Weight φ)
    (hI : Waits.criterion γ φ = ⊤) (hr : 0 < r) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧ Waits.criterion γ ψ = ⊤ ∧
      ∃ (hW : MonotoneOn (fun x => ψ x + γ x) (Ici 1))
        (hc : ContinuousOn (fun x => ψ x + γ x) (Ici 1)),
        Osgood.stieltjesIntegral γ hW hc = ⊤ := by
  obtain ⟨hg, hg0, θ, hθ, hq⟩ := hγ
  have hm : MonotoneOn γ (Ici 1) := hg.mono (Ici_subset_Ici.mpr zero_le_one)
  have hp : ∀ x ≥ 1, 0 ≤ γ x := fun x hx => hg0 x (zero_le_one.trans hx)
  obtain ⟨ψ, hc, hψ, hψ0, hle, htop, hW, hC, hd⟩ :=
    exists_stieltjes_minorant hm hp hθ hq hφ.1 hφ.2
      ((Waits.infinite_iff hg hg0 hφ.1 hφ.2).mpr hI) hr
  exact ⟨ψ, hc, hψ, hψ0, hle, (Waits.infinite_iff hg hg0 (hψ.monotoneOn _)
    (fun x _ => hψ0 x)).mp htop, hW, hC,
    (Osgood.diverges_iff_stieltjes_top hp hm hW hC).mp
      ((Osgood.diverges_iff_stieltjes hp hm hW hC).mpr hd)⟩

end Damping.Dini
