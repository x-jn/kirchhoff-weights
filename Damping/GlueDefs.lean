module

public import Damping.LocalDefs

@[expose] public section

/-!
# Local well-posedness inputs to continuation

These two propositions specify the local lifespan and uniqueness needed
for gluing. Neither assumes a maximal solution or a continuation theorem.
-/

noncomputable section

open Set MeasureTheory

namespace Damping.Local

variable {Y : Type*} [MeasurableSpace Y]

/-- Uniform local existence, with the initial time free. Only the differentiated
part of the data norm enters the lower bound for the lifespan. -/
def UniformLocal (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : ℝ) (u₀ v₀ : Y → E), InDomain ν ω u₀ v₀ →
      (∫ y, density (ω y) (u₀ y) (v₀ y) ∂ν) ≤ B →
        ∃ u v, IsSolution ν ω g m (Icc a (a + δ)) a u₀ v₀ u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness on closed initial intervals, with one exceptional spectral
null set for all times of each pair of trajectories. -/
def UniqueClosed (ν : Measure Y) (ω g : Y → ℝ) (m : ℝ → ℝ)
    (u₀ v₀ : Y → E) : Prop :=
  ∀ (b : ℝ) (u v U V : ℝ → Y → E),
    IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ u v →
    IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ U V →
      ∀ᵐ y ∂ν, ∀ t ∈ Icc 0 b, u t y = U t y ∧ v t y = V t y

end Damping.Local
