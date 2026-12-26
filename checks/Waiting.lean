module

import Solution

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Weights Kirchhoff.Threshold
open Kirchhoff.Unified Damping.Terminal Filter Set
open scoped Topology

example :
    ∃ a L U A μ : ℝ, 1 < a ∧ a < 2 ∧ 0 < L ∧ L < U ∧ 2 + a * U ≤ A ∧ 0 < μ ∧
      ∀ ϑ : ℝ, ϑ < 1 → ∃ Ω₀ : Label → ℝ,
        (∀ i, L * a^i.1 ≤ Ω₀ i ∧ Ω₀ i ≤ U * a^i.1) ∧
        ∀ (g : ℝ → ℝ) (V S H : ℝ → ℕ → ℝ), Stage.WaitFamily a A ϑ g V S H →
          WaitingConclusion a L A μ Ω₀ g H :=
  fixed_family

example :
    ∃ a L A μ : ℝ, 1 < a ∧ 0 < L ∧ L < A ∧ 0 < μ ∧
      ∃ Ω₀ : Label → ℝ, ∀ H : ℝ → ℕ → ℝ,
      (∀ᶠ R : ℝ in atTop, ∀ j, Real.sqrt (Damping.Waits.freq R a j) ≤ H R j ∧
        H R j ≤ H R (j+1)) →
      (∀ᶠ R : ℝ in atTop, Summable (fun j => H R j / Damping.Waits.freq R a j)) →
      Tendsto (fun R => ∑' j, H R j / Damping.Waits.freq R a j) atTop (𝓝 0) →
      WaitingConclusion a L A μ Ω₀ (fun _ => 0) H :=
  square_root_waits

example (χ : ℝ → ℝ) (hw : IsWeight χ) (hf : FiniteWeight χ) : Breakdown χ :=
  undamped_from_original_waits χ hw hf

example {a L A μ : ℝ} {Ω₀ : Label → ℝ} {g : ℝ → ℝ} {H : ℝ → ℕ → ℝ}
    (h : WaitingConclusion a L A μ Ω₀ g H) {ε : ℝ} (he : 0 < ε) :
    ∃ R₀ ≥ (1 : ℝ), ∀ R ≥ R₀, ∃ (ω : Label → ℕ) (T : ℝ) (u : ℝ → ℝ → ℝ),
      T ∈ Ioo 0 ε ∧ Function.Injective ω ∧
      (∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) →
        |sineCoefficient (u 0) (ω i)| + |sineCoefficient (velocity u 0) (ω i)| ≤
          16000 * Real.exp (-μ * H R (i.1-1))) ∧
      Damping.String.PhysicalSingularity g (fun _ => 0) T (1001/2) u := by
  obtain ⟨R₀,hR,hf⟩ := h ε he
  refine ⟨R₀,hR,?_⟩
  intro R hRR
  obtain ⟨ω,T,u,_,_,hw,hT,_⟩ := hf R hRR
  exact ⟨ω,T,u,⟨hw.physical.time_pos,hT⟩,hw.data.injective,hw.data.estimate,hw.physical⟩

#print axioms Damping.Clusters.Certified.general_solver
#print axioms Kirchhoff.Threshold.waiting_of_solver
#print axioms Kirchhoff.Threshold.fixed_family
#print axioms Kirchhoff.Threshold.square_root_waits
#print axioms Kirchhoff.Threshold.undamped_from_original_waits
#print axioms Kirchhoff.Weights.Phase.Atomic.zero_weighted
