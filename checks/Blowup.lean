module

import Solution

open Kirchhoff Kirchhoff.Weights MeasureTheory Set Filter
open scoped Topology

variable {γ φ : ℝ → ℝ}

example (hφ : IsWeight φ) (hf : IntegrableOn (fun x => φ x / x^2) (Ici 1)) :
  ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧ (∀ Θ q : ℝ, 0 < Θ → 0 < q →
      Summable (fun n => Real.exp (Θ * φ (freq n)) * freq n ^ q *
        (coeff f n ^ 2 + coeff g n ^ 2))) ∧ SmoothSolution u T f g ∧
    (∀ t ∈ Ico 0 T, ∀ q : ℝ, 0 ≤ q → InDomain q (u t) ∧ InDomain q (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
    NoStrongTrace u T ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop :=
  finite_direction φ hφ hf

example (hγ : Damping.RegularDamping γ) (hφ : Damping.Weight φ)
    (hf : Damping.Converges γ φ) : Damping.String.Counterexample γ φ :=
  Damping.negative_case γ φ hγ hφ hf

example (hγ : Damping.RegularDamping γ) (hφ : Damping.Weight φ)
    (hf : Damping.Converges γ φ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T ∈ Ioo 0 τ, ∃ w, Damping.String.PhysicalSingularity γ φ T (1001/2) w ∧
      4 * (∫ t in Ico 0 T, Damping.String.spatialPower γ w t) < ε := by
  obtain ⟨Q,S,hS,hT,hL⟩ := Damping.short_strong_string hγ hφ hf hτ hε
  have h := hS.physical
  rw [show ((1001/2000:ℝ)/2)/(1/2000) = 1001/2 by norm_num] at h
  exact ⟨S.time,⟨h.time_pos,hT⟩,S.field,h,hL⟩

#print axioms Damping.negative_case
#print axioms Damping.physical_counterexample
#print axioms Damping.short_strong_string
#print axioms Kirchhoff.Weights.finite_direction
#print axioms Kirchhoff.Weights.breakdown_iff_finite
#print axioms Kirchhoff.Weights.global_iff_divergent
#print axioms Kirchhoff.Weights.short_string
