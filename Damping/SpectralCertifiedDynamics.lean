module

public import Damping.SpectralCertified
public import Damping.SpectralCentralBridge
public import Damping.SpectralDilationExample
public import Damping.SpectralRounding

@[expose] public section

/-!
# Remaining finite estimates with all frequency choices in order

The packet dynamics may require an arbitrarily small positive rate,
then an arbitrarily large width and a period chosen after the width.
The array, the physical waiting family and every relative frequency
used in a run are tied to one certified choice.
-/

noncomputable section
namespace Damping.Clusters

open Set MeasureTheory Filter Topology Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled Kirchhoff

variable {Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ φ : ℝ → ℝ} {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}

/-- No compactness, loss limit, or infinite system occurs in this hypothesis. -/
def FiniteDynamics (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) (γ φ : ℝ → ℝ) : Prop :=
  ∀ s : Certified γ φ, s.Available →
    ∃ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ → μ < s.δ →
      ∃ Z ρ : ℝ, 0 < Z ∧ ∃ᶠ K : ℕ in atTop, s.Width Z ρ μ K →
        ∃ p : ℕ, ∃ _hp : NeZero p, 2*K+6 < p ∧
          ∀ z : Param p, s.Selected μ K z →
            CentralAt U ω γ φ s.a s.A s.L s.k K (Ω s.a 1 (18/5) (factors z)) (1/4)

theorem FiniteDynamics.select (h : FiniteDynamics U ω γ φ) (s : Certified γ φ)
    (hs : s.Available) :
    ∃ K p : ℕ, ∃ _hp : NeZero p, ∃ z : Param p,
      Chosen (piecesOf s.P) s.a 1 (18/5) s.lo s.hi K z ∧
      ScheduledAt U ω γ φ s.a s.A s.L s.k K (Ω s.a 1 (18/5) (factors z)) (1/4) := by
  obtain ⟨μ,hμ,hμ₀,hμδ,hwidth⟩ := ((h s hs).and_eventually hs).exists
  obtain ⟨Z,ρ,hZ,hK⟩ := hμ hμ₀ hμδ
  obtain ⟨K,huse,hw,hz⟩ := (hK.and_eventually (hwidth Z ρ hZ)).exists
  obtain ⟨p,hp,hp',hpre⟩ := huse hw
  obtain ⟨z,hsz⟩ := hz p hp'
  exact ⟨K,p,hp,z,hsz.chosen,(hpre z hsz).scheduled s.grows s.cap s.schedule⟩

end Damping.Clusters

namespace Damping.Spectral

open Set MeasureTheory Filter Damping.Clusters

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ}

set_option maxRecDepth 4096 in
theorem example_of_dynamics {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ}
    (hA : IsSelfAdjoint A) (hn : Nonnegative A) (hU : Represents A U ω)
    (hrel : Dilation.SmallCover A)
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Converges γ φ)
    (h : FiniteDynamics U ω γ φ) {ε : ℝ} (hε : 0 < ε) :
    OperatorExample hA hn γ φ ε := by
  obtain ⟨s,hs⟩ := Certified.exists_available hγ hφ hfin
  obtain ⟨K,p,hp,z,hz,hmake⟩ := h.select s hs
  exact example_of_schedule_at hA hn hU hrel hγ hφ hfin hz s.cap s.offset s.shift
    s.schedule s.windows hmake hε

/-- The canonical direct sum is constructed from the original graph.
The only remaining hypothesis is a finite-dimensional construction. -/
theorem operator_of_dynamics (hA : IsSelfAdjoint A) (hn : Nonnegative A)
    (hrel : Kirchhoff.Weights.RelativelyDense (Kirchhoff.Weights.frequencySpectrum A))
    (hγ : RegularDamping γ) (hφ : Weight φ) (hfin : Waits.criterion γ φ < ⊤)
    (h : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y)
      (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ), Represents A U ω →
      ∀ b : ℝ, 0 < b → b ≤ 1 → RegularDamping (Dilation.drag b γ) →
        Weight (Dilation.test b φ) → Converges (Dilation.drag b γ) (Dilation.test b φ) →
        FiniteDynamics U (fun y => b * ω y) (Dilation.drag b γ) (Dilation.test b φ)) :
    ∀ ε : ℝ, 0 < ε → OperatorExample hA hn γ φ ε := by
  intro ε hε
  apply normalize_example hA hn hrel hγ hφ hfin
  intro Y inst ν U ω hU b hb hb' B hV hB hm hcover hg hw hi
  exact example_of_dynamics hB hm hV hcover hg hw hi (h Y ν U ω hU b hb hb' hg hw hi) hε

end Damping.Spectral
