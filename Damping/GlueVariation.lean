module

public import Damping.Glue
public import Damping.GlueEnergy
public import Damping.ModalKirchhoff

@[expose] public section

/-!
# Continuation by finite total variation of the strain

The control is on all frequencies, including the kernel. A single bound on
the primitive of the absolute strain derivative bounds the differentiated
graph norm at the same time, with a constant uniform in that time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Damping.Local

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u₀ v₀ : Y → E} {u v : ℝ → Y → E} {μ T : ℝ} {J : Set ℝ} {r : ℝ → ℝ}

/-- For bounded accumulated variation the differentiated graph density
has a uniform integrable majorant. This uses no spectral gap. -/
theorem IsSolution.majorant_of_variation_le
    (hs : IsSolution ν ω g m J 0 u₀ v₀ u v) (hJ : J.OrdConnected)
    (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hr : ContinuousOn r J)
    (hd : ∀ t ∈ J, HasDerivWithinAt (fun s => strain ν ω (u s)) (r t) J t)
    (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂ν, ∀ t ∈ J, 0 ≤ t → (∫ z in (0:ℝ)..t, |r z|) ≤ A →
      density (ω y) (u t y) (v t y) ≤ C * density (ω y) (u₀ y) (v₀ y) := by
  let S := fun s => strain ν ω (u s)
  have hS0 : ∀ s, 0 ≤ S s := fun s => integral_nonneg (fun _ => sq_nonneg _)
  have hc : ∀ s, μ ≤ m (S s) := fun s => hmμ _ (hS0 s)
  have hc₀ : 0 ≤ m (S 0) := hμ.le.trans (hc 0)
  obtain ⟨K, hK⟩ := lipschitzOn_range_of_variation hm S r A
  refine ⟨(1 + 1 / μ) * (1 + m (S 0)) * Real.exp ((K : ℝ) * A / μ), by positivity, ?_⟩
  filter_upwards [hs.modes] with y hy t ht ht₀ hA
  have hsub : Icc 0 t ⊆ J := hJ.out hs.start ht
  have hr' := hr.mono hsub
  have hd' : ∀ s ∈ Icc 0 t, HasDerivWithinAt S (r s) (Icc 0 t) s :=
    fun s hs' => (hd s (hsub hs')).mono hsub
  have hlip := hK t ht₀ hd' hr' (fun s _ => hS0 s) hA
  have hmode : IsModal (Icc 0 t) 0 (ω y) (g y) (fun s => m (S s))
      (u₀ y) (v₀ y) (fun s => u s y) (fun s => v s y) :=
    ⟨hy.initialU, hy.initialV, fun s h => (hy.du s (hsub h)).mono hsub,
      fun s h => (hy.dv s (hsub h)).mono hsub⟩
  have hExp : Real.exp (Modal.variation K 0 r t / μ) ≤ Real.exp ((K : ℝ) * A / μ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA K.coe_nonneg) hμ.le)
  have he := Modal.energy_kirchhoff ht₀ hμ (hg y) hlip (fun s _ => hc s) hr' hd' hmode
  exact density_le_of_modal_energy (hω y) hμ (hc t) hc₀ (Real.exp_pos _).le
    (he.trans (mul_le_mul_of_nonneg_left hExp (Modal.energy_nonneg hc₀ _ _)))

/-- Bound the mass of this majorant using the actual initial graph data. -/
theorem IsSolution.bound_of_variation_le
    (hs : IsSolution ν ω g m J 0 u₀ v₀ u v) (hJ : J.OrdConnected)
    (hD : InDomain ν ω u₀ v₀) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hr : ContinuousOn r J)
    (hd : ∀ t ∈ J, HasDerivWithinAt (fun s => strain ν ω (u s)) (r t) J t)
    (A : ℝ) :
    ∃ B : ℝ, ∀ t ∈ J, 0 ≤ t → (∫ z in (0:ℝ)..t, |r z|) ≤ A →
      (∫ y, density (ω y) (u t y) (v t y) ∂ν) ≤ B := by
  obtain ⟨C, _, hC⟩ := hs.majorant_of_variation_le hJ hω hg hm hμ hmμ hr hd A
  refine ⟨∫ y, C * density (ω y) (u₀ y) (v₀ y) ∂ν, ?_⟩
  intro t ht ht₀ hA
  exact integral_mono_ae (hs.domain t ht).weighted (hD.weighted.const_mul C)
    (hC.mono fun _ h => h t ht ht₀ hA)

/-- Finite-endpoint divergence of the graph norm forces the primitive of
the absolute strain derivative to tend to infinity along the full left filter. -/
theorem IsSolution.variation_tendsto_of_density_tendsto
    (hs : IsSolution ν ω g m (Ico 0 T) 0 u₀ v₀ u v)
    (hD : InDomain ν ω u₀ v₀) (hω : ∀ y, 0 ≤ ω y) (hg : ∀ y, 0 ≤ g y)
    (hm : LocallyLipschitzOn (Ici 0) m) (hμ : 0 < μ) (hmμ : ∀ x ≥ 0, μ ≤ m x)
    (hr : ContinuousOn r (Ico 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => strain ν ω (u s)) (r t) (Ico 0 T) t)
    (hdiv : Tendsto (fun t => ∫ y, density (ω y) (u t y) (v t y) ∂ν) (𝓝[<] T) atTop) :
    Tendsto (fun t => ∫ z in (0:ℝ)..t, |r z|) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro A
  obtain ⟨B, hB⟩ := hs.bound_of_variation_le ordConnected_Ico hD hω hg hm hμ hmμ hr hd A
  filter_upwards [Ioo_mem_nhdsLT hs.start.2, hdiv.eventually (eventually_gt_atTop B)]
    with t ht htB
  exact le_of_not_gt fun hA => htB.not_ge (hB t ⟨ht.1.le, ht.2⟩ ht.1.le hA.le)

/-- Non-integrability at the endpoint follows from the primitive. We use
the integrability hypothesis before comparing any real-valued integrals. -/
theorem not_integrableOn_of_variation_tendsto (hT : 0 < T)
    (hdiv : Tendsto (fun t => ∫ z in (0:ℝ)..t, |r z|) (𝓝[<] T) atTop) :
    ¬ IntegrableOn (fun z => |r z|) (Ico 0 T) := by
  intro h
  let B := ∫ z in Ico (0:ℝ) T, |r z|
  have hpos : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  obtain ⟨t, ht, htB⟩ := (hpos.and (hdiv.eventually (eventually_gt_atTop B))).exists
  apply htB.not_ge
  rw [intervalIntegral.integral_of_le ht.1.le]
  have hsub : Ioc (0:ℝ) t ⊆ Ico 0 T :=
    fun z hz => ⟨hz.1.le, hz.2.trans_lt ht.2⟩
  exact setIntegral_mono_set h (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallySubset

end Damping.Local
