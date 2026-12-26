module

public import Damping.EnergyRepresented
public import Damping.LocalStrong

@[expose] public section

/-!
# Strong continuity of the energy variables and the square-root loss

The graph topology controls both unbounded multipliers that occur in the
balance. Their representatives in the original Hilbert space are norm
continuous. The square-root damping applied to the velocity belongs to
time L² over the whole forward lifespan, with an explicit bound.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Damping.Energy

variable {E Y H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] [NormedAddCommGroup H]
  {ν : Measure Y} {ω g : Y → ℝ} {m : ℝ → ℝ}
  {u v : ℝ → Y → E} {u₀ v₀ : Y → E} {J : Set ℝ} {a G μ : ℝ}
  {U : H → Lp E 2 ν} {X W : ℝ → H}

/-- The displacement after multiplication by the frequency is continuous.
Zero frequency is retained in the representation. -/
theorem continuousOn_strain_field (h : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω) (hU : Isometry U)
    (hX : ∀ t ∈ J, ⇑(U (X t)) =ᵐ[ν] (fun y => ω y • u t y)) :
    ContinuousOn X J := by
  have hb (y : Y) (x z : E) :
      ‖ω y • x‖ ^ 2 ≤ 1 * (‖x‖ ^ 2 + Local.density (ω y) x z) := by
    rw [one_mul]
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact (le_add_of_nonneg_right (sq_nonneg ‖z‖)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hω y)))
  obtain ⟨F, hF, hc⟩ := h.continuous_observation hω hmω (fun y x _ => ω y • x)
    (fun t ht => hmω.aestronglyMeasurable.smul (h.domain t ht).measU)
    (fun _ _ _ _ _ => (smul_sub _ _ _).symm) hb
  exact hU.comp_continuousOn_iff.mp (hc.congr fun t ht =>
    Lp.ext ((hX t ht).trans (hF t ht).symm))

/-- Continuity of the velocity after the square-root damping multiplier,
without a spectral gap or a continuity condition on the multiplier. -/
theorem continuousOn_sqrt_loss (h : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hG : 0 ≤ G)
    (hgG : ∀ y, g y ≤ G * (1 + ω y)) (hU : Isometry U)
    (hW : ∀ t ∈ J, ⇑(U (W t)) =ᵐ[ν] (fun y => Real.sqrt (g y) • v t y)) :
    ContinuousOn W J := by
  obtain ⟨F, hF, hc⟩ := h.continuous_velocity hω hmω hmg.sqrt hG
    (fun y => by rw [Real.sq_sqrt (hg y)]; exact hgG y)
  exact hU.comp_continuousOn_iff.mp (hc.congr fun t ht =>
    Lp.ext ((hW t ht).trans (hF t ht).symm))

/-- Hilbert-space version of the loss identity on the whole lifespan.
The scalar terminal limit does not assume a terminal Hilbert-space state. -/
theorem represented_lifetime (h : Local.IsSolution ν ω g m J a u₀ v₀ u v)
    (hJ : J.OrdConnected) (hω : ∀ y, 0 ≤ ω y) (hmω : Measurable ω)
    (hg : ∀ y, 0 ≤ g y) (hmg : Measurable g) (hG : 0 ≤ G)
    (hgG : ∀ y, g y ≤ G * (1 + ω y)) (hm : ContinuousOn m (Ici 0))
    (hμ : 0 < μ) (hμm : ∀ S ≥ 0, μ ≤ m S)
    (hU : Isometry U) (hn : ∀ z : H, ‖U z‖ = ‖z‖) {V : ℝ → H}
    (hV : ∀ t ∈ J, ⇑(U (V t)) =ᵐ[ν] v t)
    (hX : ∀ t ∈ J, ⇑(U (X t)) =ᵐ[ν] (fun y => ω y • u t y))
    (hW : ∀ t ∈ J, ⇑(U (W t)) =ᵐ[ν] (fun y => Real.sqrt (g y) • v t y)) :
    MemLp W 2 (volume.restrict (J ∩ Ici a)) ∧
    4 * (∫ r in J ∩ Ici a, ‖W r‖ ^ 2) ≤ total ν ω m u₀ v₀ ∧
    Tendsto (fun t : ↥(J ∩ Ici a) => ‖V t‖ ^ 2 + potential m (‖X t‖ ^ 2)) atTop
      (𝓝 (total ν ω m u₀ v₀ - 4 * (∫ r in J ∩ Ici a, ‖W r‖ ^ 2))) := by
  have hc := continuousOn_sqrt_loss h hω hmω hg hmg hG hgG hU hW
  have hS : MeasurableSet (J ∩ Ici a) := hJ.measurableSet.inter measurableSet_Ici
  have he : (fun r => ∫ y, g y * ‖v r y‖ ^ 2 ∂ν) =ᵐ[volume.restrict (J ∩ Ici a)]
      (fun r => ‖W r‖ ^ 2) := ae_restrict_of_forall_mem hS fun r hr =>
    (norm_sq_sqrt_loss (p := v r) hn hg (hW r hr.1)).symm
  obtain ⟨hi, hb, ht⟩ := lifetime_balance h hJ hω hmω hg hmg hG hgG hm hμ hμm
  rw [integral_congr_ae he] at hb ht
  refine ⟨(memLp_two_iff_integrable_sq_norm
    ((hc.mono inter_subset_left).aestronglyMeasurable hS)).mpr (Integrable.congr hi he), hb, ?_⟩
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  change total ν ω m (u t) (v t) = ‖V t‖ ^ 2 + potential m (‖X t‖ ^ 2)
  rw [norm_sq_represented hn (hV t t.2.1), norm_sq_represented hn (hX t t.2.1)]
  rfl

end Damping.Energy
