module

public import Damping.ModalGrowth
public import Damping.ModalDissipation
public import Damping.ModalSpectral
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

/-!
# High-frequency estimate with constants chosen uniformly on the lifetime

This file collects the modal part of the global argument. The upper
strain bound is supplied by the total-energy identity. No bound on the
total variation of the strain is used in the estimate below.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Damping.Modal

variable {J : Set ℝ} {m S : ℝ → ℝ} {B μ G : ℝ}

/-- A Lipschitz constant on the whole strain range, chosen at least one. -/
theorem exists_range_lipschitz (hm : LocallyLipschitzOn (Ici 0) m)
    (hS : ∀ t ∈ J, S t ∈ Icc 0 B) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ LipschitzOnWith K m (S '' J) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := (0 : ℝ)) (b := B)) (hm.mono Icc_subset_Ici_self)
  refine ⟨max K 1, le_max_right _ _, (hK.weaken (le_max_left _ _)).mono ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hS t ht

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω γ : Y → ℝ} {S' : ℝ → ℝ}
    {u₀ v₀ : Y → E} {u v : ℝ → Y → E}

/-- A global-in-parameter version of the modal estimate for a given solution. -/
theorem uniform_one_frequency
    (hsol : Local.IsSolution ν ω γ m J 0 u₀ v₀ u v)
    (hJ : J.OrdConnected) (hpos : J ⊆ Ici 0)
    (hμ : 0 < μ) (hG : 0 ≤ G) (hγ : ∀ᵐ η ∂ν, 0 ≤ γ η ∧ γ η ≤ G * (1 + ω η))
    (hm : LocallyLipschitzOn (Ici 0) m) (hmμ : ∀ s ≥ 0, μ ≤ m s)
    (hB : ∀ t ∈ J, Local.strain ν ω (u t) ≤ B)
    (hS' : ContinuousOn S' J)
    (hSd : ∀ t ∈ J, HasDerivWithinAt (fun s => Local.strain ν ω (u s)) (S' t) J t) :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      LipschitzOnWith K m ((fun t => Local.strain ν ω (u t)) '' J) ∧
      ∃ k > (0 : ℝ), ∀ᵐ η ∂ν, 1 ≤ ω η → ∀ t ∈ J,
        energy (m (Local.strain ν ω (u t))) (ω η • u t η) (v t η) ≤
          3 * energy (m (Local.strain ν ω (u 0))) (ω η • u₀ η) (v₀ η) *
            Real.exp (2 / μ * variation K 0 S' t - k * γ η * t) := by
  let σ := fun t => Local.strain ν ω (u t)
  have hσ (t : ℝ) : 0 ≤ σ t := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨K, hK, hlip⟩ := exists_range_lipschitz (S := σ) (J := J) (B := B) hm
    (fun t ht => ⟨hσ t, hB t ht⟩)
  obtain ⟨κ, hκ, _, hsmall, hdamp⟩ := exists_kappa hμ (by positivity : 0 ≤ 2 * G)
  have he := one_frequency_ae hsol hμ hG hγ (S := σ) (fun _ _ => rfl) hlip
    (fun t _ => hmμ _ (hσ t)) hS' hSd hκ.le hsmall hdamp
  exact ⟨K, hK, hlip, 2 * κ / 3, by positivity, he.mono
    fun _ hη hω t ht => hη hω t (hpos ht) (hJ.out hsol.start ht)⟩

end Damping.Modal
