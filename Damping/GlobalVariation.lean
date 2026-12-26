module

public import Damping.ModalEstimates
public import Damping.SplitSolution

@[expose] public section

/-!
# The variation bound on the actual trajectory

On a bounded lifetime we split starting halfway to the endpoint. A bound
on an unbounded lifetime uses a spectral gap and a strictly positive floor
for the damping. In that case the split can start at any positive time.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace Damping

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω : Y → ℝ} {m γ δ φ : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {μ a T : ℝ}

/-- A single constant serves on the entire interval. -/
theorem estimates_of_profiles (hprofiles : GlobalProfiles γ δ φ)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hμm : ∀ s ≥ 0, μ ≤ m s)
    (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) (hD : Local.InDomain ν ω u₀ v₀)
    (hdata : HasData ν ω φ u₀ v₀)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m J 0 u₀ v₀ u v)
    (hJ : J.OrdConnected) (hp : J ⊆ Ici 0) (ha : 0 < a) (haJ : a ∈ J)
    (horizon : (∃ M : ℝ, ∀ t ∈ J, t ≤ M) ∨
      (∃ η > (0 : ℝ), ∀ᵐ y ∂ν, 1 ≤ ω y ∧ η ≤ γ (ω y))) :
    ∃ (K : ℝ≥0) (k M : ℝ), ForwardBounds ν ω (γ ∘ ω) m J u₀ v₀ u v K μ k ∧
      ∀ t ∈ J, Modal.variation K 0 (fun s => Local.strainRate ν ω (u s) (v s)) t ≤ M := by
  obtain ⟨G, hG, hgG⟩ := hprofiles.2.2.1
  obtain ⟨K, k, hb⟩ := Modal.estimates hs hJ hp hω hmω
    (fun y => hprofiles.2.1 _ (hω y)) (hprofiles.1.comp hmω)
    hG (fun y => hgG _ (hω y)) hm hμ hμm
  obtain ⟨M, hM⟩ := hb.bounded_variation hprofiles hs hJ hp hω hmω hμ hμm hD hdata
    ha haJ horizon
  exact ⟨K, k, M, hb, hM⟩

/-- Finite-lifetime variation control, with no spectral gap or damping
floor. It also covers the undamped problem. -/
theorem finite_variation_of_profiles (hprofiles : GlobalProfiles γ δ φ)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀)
    (hT : 0 < T) (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ico 0 T) 0 u₀ v₀ u v) :
    ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) T, (∫ z in (0:ℝ)..t, |Local.strainRate ν ω (u z) (v z)|) ≤ M := by
  obtain ⟨hm, μ, hμ, hμm⟩ := hLaw
  have ha : 0 < T / 2 := half_pos hT
  obtain ⟨K, k, M, hb, hM⟩ := estimates_of_profiles hprofiles hm hμ hμm hmω hω hD hdata
    hs ordConnected_Ico Ico_subset_Ici_self ha ⟨ha.le, half_lt_self hT⟩
    (Or.inl ⟨T, fun _ ht => ht.2.le⟩)
  refine ⟨M, fun t ht => le_trans ?_ (hM t ht)⟩
  have hK : 1 ≤ (K : ℝ) := by exact_mod_cast hb.one_le
  exact le_mul_of_one_le_left
    (intervalIntegral.integral_nonneg ht.1 (fun _ _ => abs_nonneg _)) hK

/-- When all active frequencies are at least one and the actual damping
is positive there with a common lower bound, the estimate is uniform in
time. The null set is chosen before quantifying over time. -/
theorem decay_of_profiles_ae (hprofiles : GlobalProfiles γ δ φ)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v)
    (hgap : ∃ η > (0 : ℝ), ∀ᵐ y ∂ν, 1 ≤ ω y ∧ η ≤ γ (ω y)) :
    Decay ν ω (γ ∘ ω) u₀ v₀ u v := by
  obtain ⟨hm, μ, hμ, hμm⟩ := hLaw
  obtain ⟨K, k, M, hb, hM⟩ := estimates_of_profiles hprofiles hm hμ hμm hmω hω hD hdata
    hs ordConnected_Ici (Subset.rfl) zero_lt_one (mem_Ici.mpr zero_le_one) (Or.inr hgap)
  have hfloor (t : ℝ) : μ ≤ m (Local.strain ν ω (u t)) :=
    hμm _ (Energy.strain_nonneg ν ω (u t))
  have hc := hμ.le.trans (hfloor 0)
  obtain ⟨_, _, hfreq⟩ := hgap
  refine ⟨_, Modal.prefactor_pos hμ hc M, k, hb.pos, ?_⟩
  filter_upwards [hfreq, hb.one_frequency] with y hy hmode t ht
  simpa only [neg_mul] using Modal.decay_of_one_frequency hμ (hfloor t) hc (hM t ht)
    (hmode hy.1 t ht)

/-- The additional decay statement under the floor on the minorant. -/
theorem decay_of_profiles (hprofiles : GlobalProfiles γ δ φ)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀)
    (hs : Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v)
    (hgap : ∀ᵐ y ∂ν, 1 ≤ ω y) (hfloor : ∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) :
    Decay ν ω (γ ∘ ω) u₀ v₀ u v := by
  obtain ⟨η, hη, hd⟩ := hfloor
  refine decay_of_profiles_ae hprofiles hLaw hmω hω hD hdata hs ⟨η, hη, ?_⟩
  filter_upwards [hgap] with y hy
  exact ⟨hy, (hd _ hy).trans (hprofiles.2.2.2.2.2.1 _ hy)⟩

end Damping
