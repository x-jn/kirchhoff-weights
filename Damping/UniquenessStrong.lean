module

public import Damping.UniquenessTerminal
public import Damping.UniquenessHilbert

@[expose] public section

/-!
# Uniqueness and the strong endpoint in Hilbert space

The spectral representatives are required to represent the vectors at
each time. Their exceptional sets in these *identifications* may depend
on time. The modal equations still hold outside one fixed null set.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.Local

open Damping.SpectralTail

variable {E H Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace Y]
  {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ} {J K : Set ℝ} {a μ T : ℝ}
  {u₀ v₀ p q : Y → E} {u v w z : ℝ → Y → E} {F : H →ₗᵢ[ℝ] Lp E 2 ν}
  {U V W Z : ℝ → H}

private theorem same_initial
    (hu : IsSolution ν ω g m J a u₀ v₀ u v) (hw : IsSolution ν ω g m K a p q w z)
    (h₁ : ∀ᵐ y ∂ν, F (U a) y = u a y ∧ F (V a) y = v a y)
    (h₂ : ∀ᵐ y ∂ν, F (W a) y = w a y ∧ F (Z a) y = z a y)
    (h₃ : U a = W a) (h₄ : V a = Z a) :
    u₀ =ᵐ[ν] p ∧ v₀ =ᵐ[ν] q := by
  rw [h₃, h₄] at h₁
  constructor
  · filter_upwards [hu.modes, hw.modes, h₁, h₂] with y hy hz h₁ h₂
    exact hy.initialU.symm.trans (h₁.1.symm.trans (h₂.1.trans hz.initialU))
  · filter_upwards [hu.modes, hw.modes, h₁, h₂] with y hy hz h₁ h₂
    exact hy.initialV.symm.trans (h₁.2.symm.trans (h₂.2.trans hz.initialV))

/-- Equality of the initial *vectors* is sufficient. In particular,
the same result applies to the undifferentiated displacement on ker A. -/
theorem IsSolution.unique_hilbert
    (hu : IsSolution ν ω g m J a u₀ v₀ u v) (hw : IsSolution ν ω g m K a p q w z)
    (hU : ∀ t ∈ J, ∀ᵐ y ∂ν, F (U t) y = u t y ∧ F (V t) y = v t y)
    (hW : ∀ t ∈ K, ∀ᵐ y ∂ν, F (W t) y = w t y ∧ F (Z t) y = z t y)
    (h₁ : U a = W a) (h₂ : V a = Z a)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hJ : J.OrdConnected) (hK : K.OrdConnected) :
    ∀ t ∈ J ∩ K, a ≤ t → U t = W t ∧ V t = Z t := by
  obtain ⟨hp,hq⟩ := same_initial hu hw (hU a hu.start) (hW a hw.start) h₁ h₂
  have h := hu.unique_ae_data hw hp hq hω hω₀ hg₀ hm hμ hmμ hJ hK
  intro t ht hat
  constructor
  · apply F.injective
    apply Lp.ext
    filter_upwards [h, hU t ht.1, hW t ht.2] with y hy h₃ h₄
    exact h₃.1.trans ((hy t ht hat).1.trans h₄.1.symm)
  · apply F.injective
    apply Lp.ext
    filter_upwards [h, hU t ht.1, hW t ht.2] with y hy h₃ h₄
    exact h₃.2.trans ((hy t ht hat).2.trans h₄.2.symm)

/-- In particular, arbitrary representatives of the same two vectors
cannot give a competing graph-class solution through the endpoint. -/
theorem IsSolution.no_extension_hilbert
    (hu : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hw : IsSolution ν ω g m K 0 p q w z) {U₀ V₀ : H}
    (hU : ∀ᵐ y ∂ν, F U₀ y = u 0 y ∧ F V₀ y = v 0 y)
    (hW : ∀ᵐ y ∂ν, F U₀ y = w 0 y ∧ F V₀ y = z 0 y)
    (hω : Measurable ω) (hω₀ : ∀ y, 0 ≤ ω y) (hg₀ : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (he : Escapes ν ω T (fun t y => ω y • u t y) v)
    (hK : K.OrdConnected) : T ∉ K := by
  obtain ⟨hp,hq⟩ := same_initial (U := fun _ => U₀) (V := fun _ => V₀)
    (W := fun _ => U₀) (Z := fun _ => V₀) hu hw hU hW rfl rfl
  exact fun hT => hu.no_extension_of_escape hω hω₀ hg₀ hm hμ hmμ he hp hq hK hT hw

end Damping.Local
