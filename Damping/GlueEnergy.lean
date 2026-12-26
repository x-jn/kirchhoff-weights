module

public import Damping.GlueDefs
public import Damping.ModalBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary estimates for the continuation criterion

A bound on accumulated strain variation at a single time controls the
whole earlier range of the constitutive law. The differentiated graph
density is bounded by the modal energy without a lower frequency cutoff.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Damping.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t μ c c₀ L ω : ℝ} {u₀ v₀ u v : E} {S r m : ℝ → ℝ}

/-- The energy lower bound can be used without dividing by the frequency. -/
theorem density_le_of_modal_energy (hω : 0 ≤ ω) (hμ : 0 < μ) (hc : μ ≤ c)
    (h₀ : 0 ≤ c₀) (hL : 0 ≤ L)
    (he : Modal.energy c (ω • u) v ≤ Modal.energy c₀ (ω • u₀) v₀ * L) :
    density ω u v ≤ ((1 + 1 / μ) * (1 + c₀) * L) * density ω u₀ v₀ := by
  have hx : ‖ω • u‖ ^ 2 ≤ 1 / μ * Modal.energy c (ω • u) v := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hμ, mul_comm]
    exact Modal.energy_ge hc _ _
  have hv : ‖v‖ ^ 2 ≤ Modal.energy c (ω • u) v :=
    le_add_of_nonneg_right (mul_nonneg (hμ.le.trans hc) (sq_nonneg _))
  have hlow : ‖ω • u‖ ^ 2 + ‖v‖ ^ 2 ≤ (1 + 1 / μ) * Modal.energy c (ω • u) v := by
    rw [add_mul, one_mul, add_comm (Modal.energy _ _ _)]
    exact add_le_add hx hv
  have hhigh : Modal.energy c₀ (ω • u₀) v₀ ≤ (1+c₀) * (‖ω • u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
    unfold Modal.energy
    linarith only [sq_nonneg ‖ω • u₀‖, mul_nonneg h₀ (sq_nonneg ‖v₀‖)]
  have hup := hlow.trans (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hhigh hL)) (by positivity))
  unfold density
  refine (mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 1 + ω)).trans ?_
  exact le_of_eq (by ring)

/-- The range up to a time with bounded variation lies in a compact interval.
The bound used here is independent of any previous energy calculation. -/
theorem range_of_variation_le (ht : 0 ≤ t)
    (hS : ∀ s ∈ Icc 0 t, HasDerivWithinAt S (r s) (Icc 0 t) s)
    (hr : ContinuousOn r (Icc 0 t)) (hpos : ∀ s ∈ Icc 0 t, 0 ≤ S s)
    {A : ℝ} (hA : (∫ z in (0:ℝ)..t, |r z|) ≤ A) :
    S '' Icc 0 t ⊆ Icc 0 (S 0 + A) := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨hpos s hs, ?_⟩
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((HasDerivWithinAt.continuousOn hS).mono hsub)
    (fun z hz => ((hS z (hsub (Ioo_subset_Icc_self hz))).mono hsub).hasDerivAt
      (Icc_mem_nhds hz.1 hz.2))
    ((hr.mono hsub).intervalIntegrable_of_Icc hs.1)
  have hdiff := intervalIntegral.norm_integral_le_integral_norm (f := r) (μ := volume) hs.1
  rw [hFTC] at hdiff
  simp only [Real.norm_eq_abs] at hdiff
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun z => |r z|) le_rfl hs.1 hs.2
    (ae_of_all _ fun z => abs_nonneg (r z)) (hr.abs.intervalIntegrable_of_Icc ht)
  linarith only [le_abs_self (S s - S 0), hdiff, hmono, hA]

/-- Choose a Lipschitz constant uniformly for all earlier portions of a
trajectory whose accumulated variation is bounded at the terminal time. -/
theorem lipschitzOn_range_of_variation (hm : LocallyLipschitzOn (Ici 0) m)
    (S r : ℝ → ℝ) (A : ℝ) :
    ∃ K : ℝ≥0, ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Icc 0 t, HasDerivWithinAt S (r s) (Icc 0 t) s) →
      ContinuousOn r (Icc 0 t) → (∀ s ∈ Icc 0 t, 0 ≤ S s) →
      (∫ z in (0:ℝ)..t, |r z|) ≤ A → LipschitzOnWith K m (S '' Icc 0 t) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Icc 0 (S 0 + A)) isCompact_Icc (hm.mono Icc_subset_Ici_self)
  exact ⟨K, fun _ ht hS hr hp hA => hK.mono (range_of_variation_le ht hS hr hp hA)⟩

end Damping.Local
