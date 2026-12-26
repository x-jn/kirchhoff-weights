module

public import Kirchhoff.Blowup

/-!
# One Gevrey wave with power-law blowup

The spectral rate and the smooth weak trace concern the same wave.
A single positive radius works for all orders at least three,
including the terminal profile.
-/

namespace Kirchhoff

open Filter Set
open scoped Topology ContDiff

public theorem gevrey_power_clock :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ),
      SmoothBreakdown T u₀ u₁ u ∧ 0 < r ∧
      (∀ s : ℝ, 3 ≤ s → GevreyData s r u₀ u₁ ∧
        (∀ t ∈ Ico 0 T, GevreyData s r (u t) (velocity u t)) ∧ GevreyData s r f g) ∧
      (∀ σ : ℝ, 0 < σ → ∃ l > 0, ∃ h > 0, ∀ᶠ t in 𝓝[<] T,
        l * (1 / (T - t)) ^ (6 * σ) ≤ normSq (1/2 + σ) (u t) + normSq σ (velocity u t) ∧
        normSq (1/2 + σ) (u t) + normSq σ (velocity u t) ≤ h * (1 / (T - t)) ^ (6 * σ)) ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      (∀ b : ℝ, InDomain b f ∧ InDomain b g) ∧
      (∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
        Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))) ∧
      ∃ D > 0, ∀ t ∈ Ico 0 T, doubledEnergy u t -
        ((∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2) = D := by
  obtain ⟨T,u₀,u₁,u,h,r,hr,h₀,hu,hg,hs,ht,_⟩ := gevrey_strengthened
  obtain ⟨_,_,f,g,_,_,_,hf,hg',hf₀,hfπ,hg₀,hgπ,hd,hm,_,_,_,_,he,hD,_⟩ := ht
  refine ⟨T,u₀,u₁,u,r,f,g,h,hr,?_,?_,hf,hg',hf₀,hfπ,hg₀,hgπ,hd,hm,_,hD,he⟩
  · intro s h₃
    have hp : (0 : ℝ) < 3 := by norm_num
    exact ⟨h₀.mono hp h₃ hr.le, fun t h => (hu t h).mono hp h₃ hr.le,
      (hg f g hm).mono hp h₃ hr.le⟩
  · intro σ hσ
    obtain ⟨l,hl,b,hb,hw⟩ := hs σ hσ
    refine ⟨l,hl,b,hb,?_⟩
    filter_upwards [hw, self_mem_nhdsWithin] with t ht (hlt : t < T)
    have hx : 0 ≤ 1 / (T - t) := one_div_nonneg.mpr (sub_nonneg.mpr hlt.le)
    rw [show 6 * σ = 3 / 2 * (4 * σ) by ring, Real.rpow_mul hx]
    exact ht

end Kirchhoff
