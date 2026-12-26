module

public import Damping.GlobalInputs
public import Damping.Statement
public import Damping.DiniData
public import Damping.SplitVariation

@[expose] public section

/-!
# Osgood estimate for the spectral Kirchhoff solution

The initial energy is computed with the actual coefficient at time zero.
The estimate uses a positive lower damping bound only on the branch with
a spectral gap. It covers the kernel of the frequency on finite intervals.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace Damping.ForwardBounds

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
    {γ δ φ m : ℝ → ℝ} {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E}
    {K : ℝ≥0} {μ k a : ℝ}

theorem bounded_variation
    (hb : ForwardBounds ν ω (γ ∘ ω) m J u₀ v₀ u v K μ k)
    (hprofiles : GlobalProfiles γ δ φ)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m J 0 u₀ v₀ u v)
    (hJ : J.OrdConnected) (hp : J ⊆ Ici 0)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hμ : 0 < μ) (hμm : ∀ s ≥ 0, μ ≤ m s)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀)
    (ha : 0 < a) (haJ : a ∈ J)
    (hfinite : (∃ M : ℝ, ∀ t ∈ J, t ≤ M) ∨
      (∃ η > (0 : ℝ), ∀ᵐ y ∂ν, 1 ≤ ω y ∧ η ≤ γ (ω y))) :
    ∃ M : ℝ, ∀ t ∈ J,
      Modal.variation K 0 (fun s => Local.strainRate ν ω (u s) (v s)) t ≤ M := by
  obtain ⟨_, hγ, _, hδ, _, hdom, hφ, _, hdiv⟩ := hprofiles
  obtain ⟨B, hB, hbounds⟩ := hb.bounds
  let c (t : ℝ) := m (Local.strain ν ω (u t))
  have hc (t : ℝ) : 0 ≤ c t :=
    hμ.le.trans (hμm _ (integral_nonneg fun _ => sq_nonneg _))
  have hf := Dini.weighted_energy hmω hD hφ.1 (hc 0) hdata
  exact Split.variation_bound
    (G := γ ∘ ω)
    (E := fun t y => Modal.energy (c t) (ω y • u t y) (v t y))
    (E₀ := fun y => Modal.energy (c 0) (ω y • u₀ y) (v₀ y))
    (c := 2 / μ) (A := (K : ℝ) / Real.sqrt μ)
    hmω (fun y => hγ _ (hω y))
    (fun t _ _ => Modal.energy_nonneg (hc t) _ _)
    (fun _ => Modal.energy_nonneg (hc 0) _ _)
    hφ.1 hδ.1 (hφ.2 1 le_rfl) hδ.2 (fun _ h => hdom _ h) hdiv
    hJ hs.start hp ha haJ (by positivity) hb.pos
    (by positivity) hB.le K.coe_nonneg (hs.continuousOn_strainRate hω hmω)
    hfinite hf hb.integrable hb.rate (fun t ht => (hbounds t ht).1)
    (fun t ht hat => (hbounds t ht).2 a ⟨ha.le, hat⟩) hb.one_frequency

end Damping.ForwardBounds
