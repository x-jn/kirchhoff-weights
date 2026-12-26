module

public import Unified.SelectSpectrum
public import Damping.SpectralWindows

@[expose] public section

/-!
# The very same centres carry the projected unit vectors

Use the scale and displacement allowance from the phase selection,
including when the widths are subsequently made dependent on the
chosen centres. Each window controls the variation of both frequency
and damping. The projections need not have finite rank.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Cascade.Factors Weights.Coupled
open Weights (frequencySpectrum)
open Damping (RegularDamping)
open Damping.Clusters Damping.Spectral
open Set MeasureTheory
open scoped InnerProductSpace

variable {a R A F C : ℝ} {p k : ℕ} [NeZero p] {z : Param p} {γ φ : ℝ → ℝ}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {B : E →ₗ.[ℝ] E}

theorem Readings.projected (h : Readings (frequencySpectrum B) γ φ a R A F C k z)
    (hU : Represents B U ω) (hB : IsSelfAdjoint B) (hγ : RegularDamping γ) :
    ∃ w : Label → ℝ, Function.Injective w ∧
      (∀ i, w i ∈ frequencySpectrum B ∧ 2 ≤ w i ∧
        |w i - R * Ω a 1 (18/5) (factors z) i| ≤ C) ∧
      ReadingBounds γ φ a R A F k w ∧
      ∀ d : Label → ℝ, (∀ i, 0 < d i) → (∀ i, d i ≤ 1) →
        let I := fun i => band γ (d i) (w i)
        Pairwise (fun i j => Disjoint (I i) (I j)) ∧
        (∀ i, w i ∈ I i ∧ I i ⊆ Ici 1 ∧
          ∀ x ∈ I i, ∀ y ∈ I i, |x-y| ≤ d i ∧ |γ x - γ y| ≤ d i) ∧
        (∀ v : Label → ℝ, (∀ i, v i ∈ I i) →
          (∀ i, |v i - R * Ω a 1 (18/5) (factors z) i| ≤ C+1) ∧
          Function.Injective v ∧ ReadingBounds γ φ a R A F k v) ∧
        ∃ G : Label → E,
          (∀ i, ‖G i‖ = 1 ∧ projection U ω hU.1 (I i) (G i) = G i) ∧
          Pairwise (fun i j => ⟪G i, G j⟫_ℝ = 0) := by
  obtain ⟨w,hi,hw,hd,hr⟩ := h.centres
  have hn : ∀ i, 2 ≤ w i := by
    have shifted (i : Label) : |(w i - 1) - w i| ≤ 1 := by
      rw [show w i - 1 - w i = -1 by ring,abs_neg,abs_one]
    have hx := h.every (fun i => w i - 1) (hr (fun i => w i - 1) shifted)
    intro i
    have hb : 1 ≤ w i - 1 := (hx.2.1 i).1
    linarith only [hb]
  refine ⟨w,hi,fun i => ⟨(hw i).1,hn i,(hw i).2⟩,
    (h.every w (hr w (fun i => by simp))).2,?_⟩
  intro d hpos hsmall I
  have hb i := regular_band hγ (hn i) (hpos i) (hsmall i)
  have near i x (hx : x ∈ I i) : |x-w i| ≤ 1 :=
    ((hb i).2.2 x hx _ (hb i).1).1.trans (hsmall i)
  have sub (i) : I i ⊆ Icc (w i - 1) (w i + 1) := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (near i x hx)
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  have dis : Pairwise (fun i j => Disjoint (I i) (I j)) :=
    fun i j hij => (hd hij).mono (sub i) (sub j)
  refine ⟨dis,hb,?_,?_⟩
  · intro v hv
    have h₁ := hr v (fun i => near i _ (hv i))
    exact ⟨h₁,h.every v h₁⟩
  choose G hG hproj using fun i => hU.unit_window hB hγ (hw i).1 (hpos i)
  exact ⟨G,fun i => ⟨hG i,hproj i⟩,fun i j hij => orthogonal_of_disjoint U ω hU.1
    measurableSet_Icc measurableSet_Icc (dis hij) (hproj i) (hproj j)⟩

end Kirchhoff.Unified.Select
