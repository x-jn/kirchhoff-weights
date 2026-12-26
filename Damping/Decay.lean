module

public import Damping.Global
public import Damping.PowersApply
public import Damping.LogWeightsSmoothing

@[expose] public section

/-!
# Power damping, pointwise decay and spectral smoothing

The comparison profile is δ√λ throughout the closed interval
1/4 ≤ σ ≤ 1/2. This avoids any sublinear-growth assumption at σ = 1/2.
-/

noncomputable section
open Set MeasureTheory Filter

namespace Damping

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : Measure Y} {ω : Y → ℝ} {m : ℝ → ℝ}
    {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {δ σ : ℝ}

/-- Smoothing follows from pointwise decay at every strictly positive
power of the frequency. Negative spatial powers are also allowed here
because zero is separated from the spectrum. -/
theorem powers_of_decay (hs : Local.IsSolution ν ω (Powers.power δ σ ∘ ω) m
      (Ici 0) 0 u₀ v₀ u v)
    (hmω : Measurable ω) (hgap : ∀ᵐ y ∂ν, 1 ≤ ω y)
    (hδ : 0 < δ) (hσ : 0 < σ)
    (hdec : Decay ν ω (Powers.power δ σ ∘ ω) u₀ v₀ u v) :
    ∀ t > (0 : ℝ), ∀ q : ℝ,
      MemLp (fun y => (ω y ^ (2 * q)) • u t y) 2 ν ∧
      MemLp (fun y => (ω y ^ (2 * q)) • v t y) 2 ν := by
  obtain ⟨C, hC, κ, hκ, he⟩ := hdec
  intro t ht q
  exact LogWeights.smoothing_of_decay hs hmω hgap hδ hσ
    (Eventually.of_forall fun _ => rfl) hC.le hκ he ht.le ht q

/-- Corollary 2.3 in a spectral representation. One solution has the
uniqueness property, the uniform modal estimate and every power of
regularity at every positive time. -/
theorem global_decay_smoothing [CompleteSpace E]
    (hδ : 0 < δ) (hσ : 1/4 ≤ σ) (hlt : σ ≤ 1/2)
    (hLaw : KirchhoffLaw m) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
    (hgap : ∀ᵐ y ∂ν, 1 ≤ ω y) (hD : Local.InDomain ν ω u₀ v₀) :
    ∃ u v, Local.IsSolution ν ω (Powers.power δ σ ∘ ω) m (Ici 0) 0 u₀ v₀ u v ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ w z,
        Local.IsSolution ν ω (Powers.power δ σ ∘ ω) m J 0 u₀ v₀ w z →
        ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) ∧
      Decay ν ω (Powers.power δ σ ∘ ω) u₀ v₀ u v ∧
      ∀ t > (0 : ℝ), ∀ q : ℝ,
        MemLp (fun y => (ω y ^ (2 * q)) • u t y) 2 ν ∧
        MemLp (fun y => (ω y ^ (2 * q)) • v t y) 2 ν := by
  have hdata : HasData ν ω (fun _ => 0) u₀ v₀ := Dini.zero_weight hmω hD
  obtain ⟨u, v, hs, hu, h⟩ := global_and_decay_of_profiles (Powers.global_profiles hδ hσ hlt)
    hLaw hmω hω hD hdata
  have hd := h hgap ⟨δ, hδ, fun _ hx => Powers.minorant_floor hδ.le hx⟩
  exact ⟨u, v, hs, hu, hd, powers_of_decay hs hmω hgap hδ (by linarith) hd⟩

end Damping
