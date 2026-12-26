module

public import Unified.WaitCorrect
public import Unified.WaitPhysical
public import Weights.PhaseArbitraryWeight
public import Weights.PhaseCertifiedString
public import Weights.WaitExamples

@[expose] public section

/-! # The construction for every admissible family and for square-root waits -/

noncomputable section
namespace Kirchhoff.Threshold

open Cascade Cascade.Factors Weights Weights.Coupled Weights.Phase Unified
open Damping.Clusters Damping.Terminal Set Filter
open scoped Topology

theorem reference_chain :
    ∃ s : Certified (fun _ => 0) (fun _ => 0), s.Available := by
  obtain ⟨hw,hf⟩ := Weights.Examples.zero_weight
  refine Certified.exists_available zero_regular (weight_iff.mpr hw) ?_
  rwa [converges_iff_profile,profile_zero]

/-- Constants for the chain are independent of the damping. A choice
of exponent fixes the nominal frequencies. The admissible family is
specified before the starting scale in `WaitingConclusion`. -/
theorem fixed_family :
    ∃ a L U A μ : ℝ, 1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧ 0 < μ ∧
      ∀ ϑ : ℝ, ϑ < 1 → ∃ Ω₀ : Label → ℝ,
        (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧
        ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily a A ϑ g V S H →
          WaitingConclusion a L A μ Ω₀ g H := by
  obtain ⟨s,hs⟩ := reference_chain
  obtain ⟨μ,hμ,h⟩ := s.general_solver hs
  have hlu : s.lo < 18/5 * s.hi := by linarith only [s.box.lower,s.box.upper]
  refine ⟨s.a,s.lo,18/5*s.hi,s.paperCap,μ,s.grows,s.upper,s.box.pos,hlu,s.paper_cap,hμ,?_⟩
  intro ϑ hϑ
  obtain ⟨K,p,hp,z,hz,d,T,hd,hT,hsolve⟩ := h ϑ hϑ
  refine ⟨Ω s.a 1 (18/5) (factors z),Atomic.nominal_bounds hz,?_⟩
  intro g V S H w
  exact waiting_of_solver w hμ hz hd hT (hsolve g V S H (w.restrict_cap s.original_cap))

theorem square_root_waits :
    ∃ a L A μ : ℝ, 1 < a ∧ 0 < L ∧ L < A ∧ 0 < μ ∧
      ∃ Ω₀ : Label → ℝ, ∀ H : ℝ → ℕ → ℝ,
      (∀ᶠ R : ℝ in atTop, ∀ j, Real.sqrt (Damping.Waits.freq R a j) ≤ H R j ∧
        H R j ≤ H R (j+1)) →
      (∀ᶠ R : ℝ in atTop, Summable (fun j => H R j / Damping.Waits.freq R a j)) →
      Tendsto (fun R => ∑' j, H R j / Damping.Waits.freq R a j) atTop (𝓝 0) →
      WaitingConclusion a L A μ Ω₀ (fun _ => 0) H := by
  obtain ⟨a,L,U,A,μ,ha,_,hl,hu,hA,hμ,h⟩ := fixed_family
  obtain ⟨Ω₀,_,hz⟩ := h (1/2) (by norm_num)
  have hla : L < A := by nlinarith only [hl,hu,hA,mul_lt_mul_of_pos_right ha (hl.trans hu)]
  refine ⟨a,L,A,μ,ha,hl,hla,hμ,Ω₀,?_⟩
  intro H h1 h2 h3
  exact hz _ _ _ H (Atomic.waits_zero A ha h1 h2 h3)

/-- A second derivation using the square-root short waits and the
undamped tail of the augmented weight, with one shift for all scales. -/
theorem undamped_from_original_waits : FiniteDirection := by
  obtain ⟨s,hs⟩ := reference_chain
  obtain ⟨μ,hμ,h⟩ := s.general_solver hs
  obtain ⟨K,p,hp,z,hz,d,T,hd,hT,hsolve⟩ := h (1/2) (by norm_num)
  exact Atomic.zero_direction hμ hz hd hT (fun H w => hsolve _ _ _ H w)

end Kirchhoff.Threshold
