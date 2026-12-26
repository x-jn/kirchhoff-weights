module

public import Weights.BoundaryRegularSpatial
public import Weights.BoundaryRegularPlot
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Recovering the Hessian from tangential rows and the trace

For a local graph one coordinate is distinguished, say n. We vary all
parameters, with zero velocity in the redundant direction n. In the other
directions the velocity is eᵢ + bᵢ eₙ. This gives the same reconstruction
in every dimension, including dimension one.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.BoundaryJet

open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {d : ℕ} {Ω U P : Set (Space d)} {J : Set ℝ}

/-- Invertibility of the normal coefficient comes directly from bₙ = -1. -/
theorem trace_coefficient_pos (n : Fin d) {b : Fin d → ℝ} (hb : b n = -1) :
    0 < ∑ i, b i ^ 2 := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ n))
  rw [hb]
  norm_num

theorem hessian_from_trace (n : Fin d) {b : Fin d → ℝ}
    {H G : Fin d → Fin d → ℝ} {f : ℝ} (hb : b n = -1)
    (hs : ∀ i j, H i j = H j i)
    (hg : ∀ i j, G i j = H i j + b i * H n j)
    (ht : -(∑ i, H i i) = f) (i j : Fin d) :
    H i j = (G i j - b i * G j n) + b i *
      (b j * ((∑ k, b k ^ 2)⁻¹ * (-f - ∑ k, (G k k - b k * G k n)))) := by
  have hm : -f - ∑ k, (G k k - b k * G k n) = (∑ k, b k ^ 2) * H n n := by
    rw [← ht, neg_neg, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, hg, hs k n]
    ring
  rw [hm, inv_mul_cancel_left₀ (trace_coefficient_pos n hb).ne', hg, hg, hs j n]
  ring

variable {Φ : Space d → Space d → Space d} {b : Fin d → Space d → Space d → ℝ}

/-- Differentiation of a pulled-back L² family in a graph direction.
The pointwise chain rule is needed only in the open set. -/
theorem tangent_plot (ho : IsOpen Ω) (hU : IsOpen U)
    (hP : IsOpen P) (hJ : UniqueDiffOn ℝ J) (n i : Fin d)
    (hm : ∀ p ∈ P, MapsTo (Φ p) U Ω)
    (hd : ∀ p ∈ P, ∀ x ∈ U, HasDerivAt (fun r : ℝ => Φ (p + r • dir i) x)
      (dir i + b i p x • dir n) 0)
    {f : ℝ → Space d → ℝ} (hf : ∀ t ∈ J, ContDiffOn ℝ ∞ (f t) Ω)
    (h : L2Plot U (J ×ˢ P) (fun z x => f z.1 (Φ z.2 x))) :
    L2Plot U (J ×ˢ P) (fun z x =>
      partialD i (f z.1) (Φ z.2 x) + b i z.2 x * partialD n (f z.1) (Φ z.2 x)) := by
  refine h.direction (hJ.prod hP.uniqueDiffOn) (0,dir i) ?_ ?_
  · rintro ⟨t,p⟩ ⟨ht,hp⟩
    have hq : ContinuousAt (fun r : ℝ => p + r • dir i) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hx := hq.eventually (hP.mem_nhds (show p + (0 : ℝ) • dir i ∈ P by simpa))
    filter_upwards [hx] with r hr
    exact ⟨by simpa using ht, hr⟩
  · rintro ⟨t,p⟩ ⟨ht,hp⟩
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have ha := ((hf t ht).contDiffAt (ho.mem_nhds (hm p hp hx))).differentiableAt (by simp)
    have h' := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd p hp x hx)
      (by simp)
    simpa [partialD, Function.comp_def, map_add, map_smul] using h'

end Kirchhoff.Weights.Domains.BoundaryJet
