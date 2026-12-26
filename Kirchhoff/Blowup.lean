module

public import Kirchhoff.CertifiedConnections
public import Kirchhoff.Analysis.GenerationBlowup

@[expose] public section

/-!
# Finite-time blow-up for the unforced classical Kirchhoff string

The same solution supplies both the quantitative and qualitative results.
The construction uses the four connections at one positive detuning.
-/

namespace Kirchhoff

/-- The weak trace, its doubled energy deficit, the rate, ordinary Sobolev
divergence and uniqueness all concern one classical wave. -/
theorem gevrey_strengthened : GevreyStrengthened (1/2000) (1001/2000) := by
  obtain ⟨_, _, h⟩ := Slow.Chain.Pattern.certified_connections
  obtain ⟨ε, _, _, _, D, _, _, M, N, _, _, _, hf, _⟩ := h.exists
  exact D.generation_blowup M N hf

/-- One fixed set of data, with a common radius, works for every order at least three. -/
theorem gevrey_three_and_above :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), SmoothBreakdown T u₀ u₁ u ∧
      ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 3 ≤ s →
        Summable (fun n : ℕ => Real.exp (2 * r * ((n : ℝ) + 1) ^ (1 / s : ℝ)) *
          (((n : ℝ) + 1)^2 * coeff u₀ n ^ 2 + coeff u₁ n ^ 2)) :=
  gevrey_strengthened.range

theorem gevrey_three : GevreyBreakdown 3 := by
  obtain ⟨T,u₀,u₁,u,hw,r,hr,hd⟩ := gevrey_three_and_above
  exact ⟨T,u₀,u₁,u,hw,r,hr,hd 3 le_rfl⟩

theorem strengthened_blowup : StrengthenedBlowup (1/2000) (1001/2000) :=
  gevrey_strengthened.strengthened

/-- One pair of smooth Dirichlet data has a finite classical lifespan,
with conserved energy, no strong terminal trace and divergence of every
strictly higher energy norm along the full left limit. -/
theorem classical_blowup : ClassicalBlowup :=
  strengthened_blowup.classical

end Kirchhoff
