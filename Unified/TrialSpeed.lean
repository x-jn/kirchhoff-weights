module

public import Unified.TrialRanges
public import Unified.FactorsSchedule

@[expose] public section

/-! # One gate for the marked and perturbed clocks -/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Cascade Cascade.Factors Filter

variable {a f g lo hi H T D δ ξ m F A β : ℝ}

theorem joint_aperture (ht : D < T) (hδ : 0 < δ) (hξ : 0 < ξ)
    (hF : 0 < F) (hm : 0 < m) (H : ℝ) :
    ∃ d v : ℝ, Ideal.Aperture D H T δ d v ξ ∧ 3*v ≤ F⁻¹*m := by
  have h := lt_min hξ (div_pos (mul_pos (inv_pos.mpr hF) hm) hδ)
  obtain ⟨d,v,hv⟩ := Ideal.apertures ht hδ h H
  exact ⟨d,v,⟨ht,hδ,hv.width,hv.radius,hv.speed,
    hv.scaled.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hδ.le),hv.small⟩,
    hv.scaled.trans ((le_div_iff₀ hδ).mp (min_le_right ..))⟩

open Damping.Waits (ups short long tail)

theorem RangeBounds.frequencies {E : ℝ} {γ φ : ℝ → ℝ} {k : ℕ}
    (h : RangeBounds a g β E hi A H) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hw : Select.WindowBounds γ φ a f g lo hi A F k) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
      ∀ (p : ℕ) [NeZero p] (b : Values p), b ∈ box lo hi →
      ∀ ω : Label → ℝ, (∀ i, |ω i - R * Ω a f g b i| ≤ 1) →
        Damping.Sparse.FrequencyBox a R β A F H ω γ
          (ups γ R a A) (short γ R a A) (long γ φ (tail γ φ) R a A k) := by
  filter_upwards [hw 1] with R hr
  refine ⟨hr.1,?_⟩
  intro p hp b hb ω ho
  exact (hr.2 p b hb ω ω ho (by simp)).2.2 β H hβ hβ₁ h.lower h.upper

end Kirchhoff.Unified.Stage
