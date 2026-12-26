module

public import Damping.DiniSmooth
public import Damping.DiniSharp
public import Damping.OsgoodStieltjes

@[expose] public section

/-!
# Dini inputs for the general global criterion

The running maximum and the Stieltjes measure in these statements are
exactly those of the general criterion. The weighted data comparison does
not require a countable spectrum or a finite underlying measure.
-/

open Set MeasureTheory

namespace Damping.Dini

variable {γ φ : ℝ → ℝ} {θ r : ℝ}

/-- For continuous weights the ordinary integral threshold agrees with
the Stieltjes condition for the original running maximum. -/
theorem stieltjes_iff_dini (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hr : 0 < r) (hW : MonotoneOn (fun x => r * φ x + γ x) (Ici 1))
    (hc : ContinuousOn (fun x => r * φ x + γ x) (Ici 1)) :
    (¬ IntegrableOn (fun x => 1 / Osgood.running γ x) (Ioi 1)
      (Osgood.highWeight hW hc).measure) ↔
      ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1) :=
  (Osgood.diverges_iff_stieltjes hγ0 hγ hW hc).symm.trans
    (diverges_running_iff hγ hγ0 hθ hquot hφ hφ0 hr)

/-- The precise continuous weight and divergent Stieltjes condition
required when applying the general criterion to the dichotomy. -/
theorem exists_stieltjes_minorant (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hr : 0 < r) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧
      (¬ IntegrableOn (fun x => (1 + γ x) * (ψ x + γ x) / x ^ 2) (Ioi 1)) ∧
      ∃ (hW : MonotoneOn (fun x => ψ x + γ x) (Ici 1))
        (hc : ContinuousOn (fun x => ψ x + γ x) (Ici 1)),
        ¬ IntegrableOn (fun x => 1 / Osgood.running γ x) (Ioi 1)
          (Osgood.highWeight hW hc).measure := by
  obtain ⟨ψ, hc, hm, hp, hle, hi, hd⟩ :=
    exists_continuous_minorant hγ hγ0 hθ hquot hφ hφ0 hI hr
  have hW : MonotoneOn (fun x => ψ x + γ x) (Ici 1) :=
    fun _ hx _ hy hxy => add_le_add (hm hxy) (hγ hx hy hxy)
  have hC : ContinuousOn (fun x => ψ x + γ x) (Ici 1) :=
    hc.continuousOn.add (damping_continuous hγ hγ0 hθ hquot)
  exact ⟨ψ, hc, hm, hp, hle, hi, hW, hC,
    (Osgood.diverges_iff_stieltjes hγ0 hγ hW hC).1 (diverges_running hγ0 hθ hquot hd)⟩

/-- A monotone damping on the physical half-line has a Borel extension.
The original values off the half-line play no role. -/
theorem measurable_extension (hγ : MonotoneOn γ (Ici 0)) :
    Measurable (fun x : ℝ => γ (max 0 x)) := by
  have hm : Monotone (fun x : ℝ => γ (max 0 x)) :=
    fun _ _ hxy => hγ (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
      (max_le_max le_rfl hxy)
  exact hm.measurable

theorem measurable_damping {Y : Type*} [MeasurableSpace Y] {ω : Y → ℝ}
    (hγ : MonotoneOn γ (Ici 0)) (hω : Measurable ω) (hω0 : ∀ y, 0 ≤ ω y) :
    Measurable (fun y => γ (ω y)) := by
  have heq : (fun y => γ (ω y)) = (fun x => γ (max 0 x)) ∘ ω := by
    funext y
    simp only [Function.comp_apply, max_eq_right (hω0 y)]
  rw [heq]
  exact (measurable_extension hγ).comp hω

/-- The high-frequency weighted integrability assumption passes to every
continuous minorant. The factor `E` can be the spectral energy density. -/
theorem data_mono {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ω E : Y → ℝ}
    {ψ : ℝ → ℝ} (hω : Measurable ω) (hE : AEMeasurable E ν)
    (hc : Continuous ψ) (hle : ∀ x ≥ 1, ψ x ≤ r * φ x)
    (hdata : IntegrableOn (fun y => ω y * Real.exp (r * φ (ω y)) * E y)
      {y | 1 ≤ ω y} ν) :
    IntegrableOn (fun y => ω y * Real.exp (ψ (ω y)) * E y) {y | 1 ≤ ω y} ν := by
  refine Integrable.mono hdata ?_ ?_
  · have hm : Measurable (fun y => ω y * Real.exp (ψ (ω y))) :=
      hω.mul (Real.continuous_exp.measurable.comp (hc.measurable.comp hω))
    exact (hm.aemeasurable.mul hE).restrict.aestronglyMeasurable
  · have hs : MeasurableSet {y | 1 ≤ ω y} := measurableSet_le measurable_const hω
    filter_upwards [ae_restrict_mem hs] with y hy
    simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hle (ω y) hy)) (norm_nonneg _))
      (norm_nonneg _)

/-- Simultaneous choice of the continuous weight, the running cutoff and
the valid high-frequency data bound for the arbitrary spectral measure. -/
theorem exists_weighted_minorant {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {ω E : Y → ℝ}
    (hγ : MonotoneOn γ (Ici 1)) (hγ0 : ∀ x ≥ 1, 0 ≤ γ x)
    (hθ : θ < 1) (hquot : MonotoneOn (fun x : ℝ => x ^ θ / (1 + γ x)) (Ici 1))
    (hφ : MonotoneOn φ (Ici 1)) (hφ0 : ∀ x ≥ 1, 0 ≤ φ x)
    (hI : ¬ IntegrableOn (fun x => (1 + γ x) * (φ x + γ x) / x ^ 2) (Ioi 1))
    (hr : 0 < r) (hω : Measurable ω) (hE : AEMeasurable E ν)
    (hdata : IntegrableOn (fun y => ω y * Real.exp (r * φ (ω y)) * E y)
      {y | 1 ≤ ω y} ν) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ≥ 1, ψ x ≤ r * φ x) ∧
      IntegrableOn (fun y => ω y * Real.exp (ψ (ω y)) * E y) {y | 1 ≤ ω y} ν ∧
      Osgood.Diverges (fun x => ψ x + γ x) (Osgood.running γ) := by
  obtain ⟨ψ, hc, hm, hp, hle, _, hd⟩ :=
    exists_continuous_minorant hγ hγ0 hθ hquot hφ hφ0 hI hr
  exact ⟨ψ, hc, hm, hp, hle, data_mono hω hE hc hle hdata, diverges_running hγ0 hθ hquot hd⟩

end Damping.Dini
