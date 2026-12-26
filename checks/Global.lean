module

import Solution

open Kirchhoff Kirchhoff.Weights MeasureTheory Set

example (φ : ℝ → ℝ) (h : IsWeight φ)
    (hdiv : ¬ IntegrableOn (fun x => φ x / x^2) (Ici 1))
    (f g : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo 0 Real.pi)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 Real.pi))) (r : ℝ) (hr : 0 < r)
    (he : Summable (fun n => Real.exp (r * φ (freq n)) * freq n *
      (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))) :
    ∃ u v : ℝ → ℝ → ℝ, u 0 =ᵐ[stringMeasure] f ∧ v 0 =ᵐ[stringMeasure] g ∧
      StringEvolution u v ∧ StrongEvolution u v :=
  global_of_divergent h hdiv ⟨r,hr,hf,hg,he⟩

#print axioms Kirchhoff.Weights.global_weighted
#print axioms Kirchhoff.Weights.global_of_divergent
