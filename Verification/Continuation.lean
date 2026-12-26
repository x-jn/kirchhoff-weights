module

import Solution

/-!
# Tests for the maximal spectral trajectory

The first test starts with the data and equation, without local existence
or uniqueness hypotheses. The remaining tests treat a given trajectory.
No test assumes a lower bound on the spectrum or on the damping.
-/

noncomputable section
open Set MeasureTheory Filter Damping Damping.Local
open scoped Topology

namespace Verification.Continuation

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {T : ℝ}
  (hD : InDomain ν ω u₀ v₀) (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y)
  (hmg : Measurable g) (hg : ∀ y, 0 ≤ g y) (hLaw : KirchhoffLaw m)

include hD hmω hω hmg hg hLaw

/-- The possible finite lifetime is positive. The variation is taken on
the half-open interval with the right derivative at zero. -/
theorem maximal :
    GloballySolvable ν ω g m u₀ v₀ ∨
    ∃ T : ℝ, 0 < T ∧ ∃ u v, IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v ∧
      (∀ J : Set ℝ, J.OrdConnected → ∀ w z, IsSolution ν ω g m J 0 u₀ v₀ w z →
        (∀ t ∈ J, 0 ≤ t → t < T) ∧
        ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → u t y = w t y ∧ v t y = z t y) ∧
      Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop ∧
      Tendsto (fun t => ∫ z in (0:ℝ)..t, |strainRate ν ω (u z) (v z)|) (𝓝[<] T) atTop ∧
      (∫⁻ z in Ico 0 T, ENNReal.ofReal
        |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) = ⊤ :=
  Damping.Local.maximal_variation_of_equation hD hmω hω hmg hg hLaw

/-- A closed extension can retain the original representatives. -/
theorem extend (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v) :
    (∃ b : ℝ, T < b ∧ ∃ U V, IsSolution ν ω g m (Icc 0 b) 0 u₀ v₀ U V ∧
      ∀ t ∈ Ico 0 T, U t = u t ∧ V t = v t) ↔
      (∫⁻ z in Ico 0 T, ENNReal.ofReal
        |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) < ⊤ :=
  hs.extend_iff_finite_variation hD hmω hω hmg hg hLaw

/-- A strong graph trace and finite variation are equivalent. -/
theorem graph_trace (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v) :
    (∃ p q, InDomain ν ω p q ∧
      (∀ t ∈ Ico 0 T, Integrable (fun y => ‖u t y - p y‖ ^ 2 +
        density (ω y) (u t y - p y) (v t y - q y)) ν) ∧
      Tendsto (fun t => ∫ y, (‖u t y - p y‖ ^ 2 +
        density (ω y) (u t y - p y) (v t y - q y)) ∂ν) (𝓝[<] T) (𝓝 0)) ↔
      (∫⁻ z in Ico 0 T, ENNReal.ofReal
        |derivWithin (fun t => strain ν ω (u t)) (Ico 0 T) z|) < ⊤ := by
  constructor
  · rintro ⟨p, q, hpq, _, hlim⟩
    exact hs.finite_variation_of_graph_limit hD hmω hω hmg hg hLaw hpq hlim
  · exact hs.graph_limit_of_finite_variation hD hmω hω hmg hg hLaw

/-- The obstruction precludes even a closed solution through the endpoint,
without assuming pointwise equality of two choices of representative. -/
theorem obstruction (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hdiv : Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop) :
    ¬ ∃ U V, IsSolution ν ω g m (Icc 0 T) 0 u₀ v₀ U V := by
  rintro ⟨U, V, hU⟩
  exact (hs.finite_variation_of_reachable hU le_rfl hmω hω hg hLaw).ne
    ((hs.infinite_variation_iff_density_tendsto hD hmω hω hmg hg hLaw).mpr hdiv)

#print axioms Damping.Local.IsSolution.paste
#print axioms Damping.Local.UniqueClosed.glue_Ico
#print axioms Damping.Local.UniqueClosed.glue_Ici
#print axioms Damping.Local.maximal_variation_of_equation
#print axioms Damping.Local.globallySolvable_of_variation_bound
#print axioms Verification.Continuation.maximal
#print axioms Verification.Continuation.extend
#print axioms Verification.Continuation.graph_trace
#print axioms Verification.Continuation.obstruction

end Verification.Continuation
