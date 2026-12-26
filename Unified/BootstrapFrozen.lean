module

public import Unified.ArcObserved
public import Damping.ArcsFrozenStop
public import Damping.ArcsBounds

@[expose] public section

/-!
# Frozen output on a single trial

The same active data are used on both sides. The external comparison
uses matrix transport even when the input coordinate is zero.
-/

noncomputable section
namespace Kirchhoff.Unified.Arc

open Damping.Arcs
open Weights.Inverse (OutputComparison)
open Cascade.UniformInverse (Space)

variable {ι J : Type*} [DecidableEq ι] [Fintype J]
    {A B : Finset ι} {i l : A} {α ω : J → A}
    {χ : Space J → Modal.Mark.Chart ↥A} {s : J → ℝ} {z Z : Space J}
    {β H T r E E' σ τ u κ ν t S C : ℝ}
    {W ρ d η : ι → ℝ} {P Q x v y w Y U : ι → ℝ → ℝ}

theorem Slots.compare_frozen (a : Slots i α ω χ s)
    (h : StartAt B A β H T r E E' σ W ρ d η P Q x v y w i (χ z))
    (hf : FrozenAt B A β H T r W ρ d η x v Y U l.val τ u κ ν t S)
    (hz : Z = readSlots ω (sample A Y U S))
    (hc : stepCost H T ν ≤ C) :
    OutputComparison s z (readSlots ω (sample A x v t)) Z (r*C) := by
  have ht := hf.actual.time
  have hH := hf.actual.control.pos.le
  have hν := hf.hit.margin
  have hr := hf.actual.scale
  have h₁ := stoppedError_nonneg hH ht hν
  have h₂ := externalLip_nonneg hH ht hν
  have hF := zero_le_one.trans (freezeFactor_ge H ht)
  have h₃ := mul_nonneg hF hr
  have h₄ := mul_le_mul_of_nonneg_right hc hr
  rw [mul_comm C,stepCost,mul_assoc] at h₄
  rw [hz]
  refine (a.ideal_pair hf.toMeeting (fun j _ => (a.input h j).1) ?_ ?_ ?_).comparison
    ((mul_nonneg (add_nonneg h₁ h₂) h₃).trans h₄)
  · intro j _
    obtain ⟨hy,hv⟩ := hf.initial _ (α j).property
    rw [hy,hv]
    exact (a.input h j).1
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) h₃).trans h₄
  · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) h₃).trans h₄

end Kirchhoff.Unified.Arc
