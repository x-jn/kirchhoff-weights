module

public import Damping.ModalEstimates
public import Damping.ModalWeightContinuity

@[expose] public section

/-!
# Propagation for a spectral Kirchhoff trajectory

On every compact initial interval of existence, the solution retains the
entire high-frequency data weight and gains the damping multiplier.
The squared norm of the weighted graph difference converges to zero.
No spectral gap, positive damping floor or Osgood condition is used.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology NNReal

namespace Damping.Modal

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m φ : ℝ → ℝ}
    {J : Set ℝ} {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {G μ : ℝ}

/-- Uniform high-frequency propagation with strong continuity for the
weighted coordinates. The gain rate works for every compact interval
and every admissible initial weight on this trajectory. -/
theorem weighted_propagation (hs : Local.IsSolution ν ω g m J 0 u₀ v₀ u v)
    (hJ : J.OrdConnected) (hp : J ⊆ Ici 0)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g)
    (hG : 0 ≤ G) (hgG : ∀ y, g y ≤ G * (1 + ω y))
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hμm : ∀ s ≥ 0, μ ≤ m s) :
    ∃ k > (0 : ℝ), ∀ T ∈ J, ∃ C > (0 : ℝ), ∀ φ : ℝ → ℝ, MonotoneOn φ (Ici 1) →
      IntegrableOn (fun y => ω y * Real.exp (φ (ω y)) *
        (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)) {y | 1 ≤ ω y} ν →
      ∀ t ∈ Icc (0 : ℝ) T,
        IntegrableOn (weightedMoment ω g φ k t (u t) (v t)) {y | 1 ≤ ω y} ν ∧
        (∫ y in {y | 1 ≤ ω y}, weightedMoment ω g φ k t (u t) (v t) y ∂ν) ≤
          C * (∫ y in {y | 1 ≤ ω y}, ω y * Real.exp (φ (ω y)) *
            (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2) ∂ν) ∧
        (∀ s ∈ Icc (0 : ℝ) T,
          IntegrableOn (momentDistance ω g φ k u v s t) {y | 1 ≤ ω y} ν) ∧
        Tendsto (fun s => ∫ y in {y | 1 ≤ ω y}, momentDistance ω g φ k u v s t y ∂ν)
          (𝓝[Icc 0 T] t) (𝓝 0) := by
  obtain ⟨K, k, he⟩ := estimates hs hJ hp hω hmω hg hmg hG hgG hm hμ hμm
  refine ⟨k, he.pos, ?_⟩
  intro T hT
  let S := {y | 1 ≤ ω y}
  let c := fun s => m (Local.strain ν ω (u s))
  let r := fun s => Local.strainRate ν ω (u s) (v s)
  let C := prefactor μ (c 0) (variation K 0 r T)
  have hc (s : ℝ) : μ ≤ c s := hμm _ (Energy.strain_nonneg ν ω (u s))
  have hc₀ := hμ.le.trans (hc 0)
  refine ⟨C, prefactor_pos hμ hc₀ _, ?_⟩
  intro φ hφ hdata t ht
  have hsub : Icc 0 T ⊆ J := hJ.out hs.start hT
  have hr : ContinuousOn r (Icc 0 T) := (hs.continuousOn_strainRate hω hmω).mono hsub
  let d := fun y => ω y * Real.exp (φ (ω y)) * (‖ω y • u₀ y‖ ^ 2 + ‖v₀ y‖ ^ 2)
  let w := weightedMoment ω g φ k t (u t) (v t)
  have hi : Integrable d (ν.restrict S) := hdata
  have hw : AEStronglyMeasurable w (ν.restrict S) :=
    measurable_moment hmω hmg hφ (hs.domain t (hsub ht)) k t
  have hn : ∀ᵐ y ∂ν.restrict S, 0 ≤ w y :=
    Eventually.of_forall fun y => mul_nonneg (mul_nonneg (hω y) (Real.exp_pos _).le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hb : ∀ᵐ y ∂ν.restrict S, ∀ s ∈ Icc 0 T,
      weightedMoment ω g φ k s (u s) (v s) y ≤ C * d y := by
    filter_upwards [Energy.ae_high ν hmω, ae_restrict_of_ae he.one_frequency] with y hy hy' s hs'
    exact weighted_at_mode hμ (hc s) hc₀ (variation_le_endpoint (K := K) hr hs') (hω y)
      (hy' hy s (hsub hs'))
  have hbt : ∀ᵐ y ∂ν.restrict S, w y ≤ C * d y := hb.mono fun _ h => h t ht
  have hi' : Integrable w (ν.restrict S) := (hi.const_mul C).mono_nonneg hw hn hbt
  have hbound := integral_mono_ae hi' (hi.const_mul C) hbt
  rw [integral_const_mul] at hbound
  refine ⟨hi', hbound, ?_, ?_⟩
  · intro s hs'
    exact integrable_moment_distance hs hsub hω hmω hmg hφ (hi.const_mul C) hb hs' ht
  · exact continuous_moment hs hsub hω hmω hmg hφ (hi.const_mul C) hb ht

end Damping.Modal
