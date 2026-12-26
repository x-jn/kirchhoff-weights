module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Simultaneous passage from finite quadrature to a measure

Positive weighted sums with a common mass have a simultaneous limit along
an ultrafilter extending the tail filter. The Riesz–Markov theorem realizes
that functional as a regular finite measure. We only use the moments that
are eventually exactly constant.
-/

open Set Filter MeasureTheory
open scoped Topology CompactlySupported
noncomputable section

namespace Damping.Cyclic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

theorem quadrature_measure {d : ℕ → ℕ}
    (r : (n : ℕ) → Fin (d n) → X) (w : (n : ℕ) → Fin (d n) → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) {mass : ℝ} (hm : ∀ n, ∑ i, w n i = mass) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.Regular ∧
      ∀ (f : X → ℝ), Continuous f → ∀ a : ℝ,
        (∀ᶠ n : ℕ in atTop, ∑ i, w n i * f (r n i) = a) →
        (∫ x, f x ∂μ) = a := by
  let Q (f : C_c(X, ℝ)) (n : ℕ) := ∑ i, w n i * f (r n i)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim (f : C_c(X, ℝ)) : ∃ l : ℝ, Tendsto (Q f) U (𝓝 l) := by
    let M := mass * ‖f.toContinuousMap‖
    have hbound (n : ℕ) : Q f n ∈ Icc (-M) M := by
      apply abs_le.mp
      calc
        _ ≤ ∑ i, |w n i * f (r n i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, w n i * ‖f.toContinuousMap‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (hw n i)]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.coe_toContinuousMap]
              using f.toContinuousMap.norm_coe_le_norm (r n i)) (hw n i)
        _ = M := by rw [← Finset.sum_mul, hm]
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
      (U.map (Q f)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        exact (show ∀ᶠ n : ℕ in (U : Filter ℕ), Q f n ∈ Icc (-M) M from
          Filter.Eventually.of_forall hbound))
    exact ⟨l, hl⟩
  choose L hL using hlim
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f g
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr ?_)
        intro n
        simp [Q, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        refine tendsto_nhds_unique (hL (c • f)) ((tendsto_const_nhds.mul (hL f)).congr ?_)
        intro n
        change c * Q f n = Q (c • f) n
        simp only [Q, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      monotone' := by
        intro f g hfg
        exact le_of_tendsto_of_tendsto (hL f) (hL g)
          (Eventually.of_forall fun n => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hfg (r n i)) (hw n i)) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, inferInstance, ?_⟩
  intro f hf a ha
  let g : C_c(X, ℝ) := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
  change (∫ x, g x ∂RealRMK.rieszMeasure Λ) = a
  rw [RealRMK.integral_rieszMeasure]
  exact tendsto_nhds_unique (hL g)
    (tendsto_const_nhds.congr' (EventuallyEq.symm (ha.filter_mono (Ultrafilter.of_le atTop))))

end Damping.Cyclic
