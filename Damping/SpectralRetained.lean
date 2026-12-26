module

public import Damping.SpectralCommonOutcome

@[expose] public section

/-!
# Retained physical energy in the operator example

Positivity of the limiting energy follows already from the absence
of the strong joint trace of strain and velocity.
-/

noncomputable section
namespace Damping.Spectral

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {γ φ : ℝ → ℝ} {hA : IsSelfAdjoint A} {hn : Nonnegative A}
    {T ε : ℝ} {P Q L D : ℝ → H}

omit [CompleteSpace H] in
theorem PhysicalBalance.left (h : PhysicalBalance L Q D T ε) (hT : 0 < T) :
    Tendsto (physicalEnergy L Q) (𝓝[<] T)
      (𝓝 (physicalEnergy L Q 0 - 4 * (∫ s in Ico 0 T, ⟪D s,Q s⟫_ℝ))) := by
  let f := fun s => ⟪D s,Q s⟫_ℝ
  have hI : IntegrableOn f (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).2 h.integrable
  have hsub : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self))
  have hp : Tendsto (fun t => ∫ r in Icc 0 t, f r) (𝓝[<] T)
      (𝓝 (∫ r in Ico 0 T, f r)) := by
    rw [← integral_Icc_eq_integral_Ico]
    exact ((intervalIntegral.continuousOn_primitive_Icc hI) T
      (right_mem_Icc.mpr hT.le)).tendsto.mono_left hsub
  refine (tendsto_const_nhds.sub (hp.const_mul 4)).congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  change physicalEnergy L Q 0 - 4 * (∫ s in Icc 0 t, f s) = physicalEnergy L Q t
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  exact sub_eq_of_eq_add (h.balance t ht).symm

theorem CommonOutcome.retained (h : CommonOutcome hA hn γ φ ε T P Q L D) :
    ∃ E : ℝ, 0 < E ∧ Tendsto (physicalEnergy L Q) (𝓝[<] T) (𝓝 E) ∧
      E + 4 * (∫ s in Ico 0 T, ⟪D s,Q s⟫_ℝ) = physicalEnergy L Q 0 ∧
      E ∈ Icc (physicalEnergy L Q 0 - ε) (physicalEnergy L Q 0) := by
  have hT := h.intrinsic.1
  have hp := h.balance.left hT
  refine ⟨_,?_,hp,sub_add_cancel _ _,ge_of_tendsto hp ?_,le_of_tendsto hp ?_⟩
  · by_contra! hnz
    have hs := hp.sqrt
    rw [Real.sqrt_eq_zero_of_nonpos hnz] at hs
    refine h.noTrace 0 0 ⟨squeeze_zero_norm (fun t => ?_) hs,squeeze_zero_norm (fun t => ?_) hs⟩
    · apply Real.le_sqrt_of_sq_le
      unfold physicalEnergy
      linarith only [sq_nonneg ‖Q t‖,sq_nonneg (‖L t‖^2)]
    · apply Real.le_sqrt_of_sq_le
      unfold physicalEnergy
      linarith only [sq_nonneg ‖L t‖,sq_nonneg (‖L t‖^2)]
  · filter_upwards [Ico_mem_nhdsLT hT] with t ht using (h.balance.bounds ht).1
  · filter_upwards [Ico_mem_nhdsLT hT] with t ht using (h.balance.bounds ht).2

end Damping.Spectral
