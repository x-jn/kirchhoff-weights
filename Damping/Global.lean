module

public import Damping.GlobalCriterion
public import Damping.GlobalVariation
public import Damping.GlueMaximal

@[expose] public section

/-!
# The global theorem for a spectral realization

The scalar coefficient is defined by the strain of the solution itself.
The spectral measure is arbitrary. In particular no discrete basis or
positive lower bound on the frequency is required for global existence.
The last theorem uses the extended Stieltjes integral directly.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Y}
    {ω : Y → ℝ} {m γ δ φ : ℝ → ℝ} {u₀ v₀ : Y → E}

/-- Global existence and uniqueness for arbitrary data in the natural graph
space satisfying the exponential condition on frequencies at least one. -/
theorem global_of_profiles (hprofiles : GlobalProfiles γ δ φ)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀) :
    GloballySolvable ν ω (γ ∘ ω) m u₀ v₀ := by
  apply Local.globallySolvable_of_variation_bound hD hmω hω
    (hprofiles.1.comp hmω) (fun y => hprofiles.2.1 _ (hω y)) hLaw
  intro T hT u v hs
  obtain ⟨M, hM⟩ := finite_variation_of_profiles hprofiles hLaw hmω hω hD hdata hT hs
  exact ⟨M, (show ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T from Ico_mem_nhdsLT hT).mono (fun t ht => hM t ht)⟩

/-- Combined statement with decay of the same solution under the two
additional lower bounds. -/
theorem global_and_decay_of_profiles (hprofiles : GlobalProfiles γ δ φ)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀) :
    ∃ u v, Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ w z, Local.IsSolution ν ω (γ ∘ ω) m J 0 u₀ v₀ w z →
        ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) ∧
      ((∀ᵐ y ∂ν, 1 ≤ ω y) → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
        Decay ν ω (γ ∘ ω) u₀ v₀ u v) := by
  obtain ⟨u, v, hs, hu⟩ := global_of_profiles hprofiles hLaw hmω hω hD hdata
  exact ⟨u, v, hs, hu, decay_of_profiles hprofiles hLaw hmω hω hD hdata hs⟩

/-- Theorem 2.1 in Stieltjes form. Only the restriction of the actual
damping to nonnegative frequencies is required to be Borel. We use no
lower bound at low frequencies, nor any regularity of the low-frequency
extensions of the two high-frequency profiles. -/
theorem global_of_stieltjes
    (hγ : Measurable (fun x : Ici (0 : ℝ) => γ x)) (hg : ∀ x ≥ 0, 0 ≤ γ x)
    (hG : ∃ G : ℝ, 0 ≤ G ∧ ∀ x ≥ 0, γ x ≤ G * (1+x))
    (hδ : Weight δ) (hcδ : ContinuousOn δ (Ici 1)) (hdom : ∀ x ≥ 1, δ x ≤ γ x)
    (hφ : Weight φ) (hcφ : ContinuousOn φ (Ici 1))
    (hdiv : Osgood.stieltjesIntegral δ (W := fun x => φ x + δ x)
      (hφ.1.add hδ.1) (hcφ.add hcδ) = ⊤)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hD : Local.InDomain ν ω u₀ v₀) (hdata : HasData ν ω φ u₀ v₀) :
    ∃ u v, Local.IsSolution ν ω (γ ∘ ω) m (Ici 0) 0 u₀ v₀ u v ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ w z, Local.IsSolution ν ω (γ ∘ ω) m J 0 u₀ v₀ w z →
        ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) ∧
      ((∀ᵐ y ∂ν, 1 ≤ ω y) → (∃ η > (0 : ℝ), ∀ x ≥ 1, η ≤ δ x) →
        Decay ν ω (γ ∘ ω) u₀ v₀ u v) := by
  let γ' (x : ℝ) := γ (max 0 x)
  have meas : Measurable γ' := by
    let p (x : ℝ) : Ici (0 : ℝ) := ⟨max 0 x, mem_Ici.mpr (le_max_left _ _)⟩
    have hp : Measurable p := Measurable.subtype_mk (measurable_const.max measurable_id)
    exact hγ.comp hp
  have agree (x : ℝ) (hx : 0 ≤ x) : γ' x = γ x :=
    congrArg γ (max_eq_right hx)
  obtain ⟨G, hG₀, hGγ⟩ := hG
  have hprofiles : GlobalProfiles γ' δ φ :=
    GlobalProfiles.of_stieltjes meas (fun x hx => (hg x hx).trans (agree x hx).ge)
      ⟨G, hG₀, fun x hx => (agree x hx).le.trans (hGγ x hx)⟩ hδ hcδ
      (fun x hx => (hdom x hx).trans (agree x (zero_le_one.trans hx)).ge)
      hφ hcφ hdiv
  have heq : γ' ∘ ω = γ ∘ ω := funext fun y => agree _ (hω y)
  rw [← heq]
  exact global_and_decay_of_profiles hprofiles hLaw hmω hω hD hdata

end Damping
