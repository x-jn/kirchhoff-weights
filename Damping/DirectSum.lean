module

public import Damping.DirectSumMeasure
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

@[expose] public section

/-!
# Disjoint unions as Hilbert direct sums

Restriction to the fibres preserves the square norm by the formula for
the integral against a sum of measures. Conversely, the measurable
representatives of an arbitrary square-summable family glue to a measurable
scalar function on the dependent sum. No countability assumption on the
family or finiteness assumption on its measures is used.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace Damping.DirectSum

variable {ι X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
variable {μ : ι → Measure X}

/-- The squared norm of an L² element as a nonnegative integral. -/
theorem integral_sq {ν : Measure X} (f : Lp 𝕜 2 ν) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def]
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    two_ne_zero (Lp.aestronglyMeasurable f)).symm

/-- Fibrewise equality permits arbitrary choices of representatives. -/
theorem integral_sq_eq_tsum (g : (Σ _ : ι, X) → 𝕜) (hg : StronglyMeasurable g)
    (F : ∀ i, Lp 𝕜 2 (μ i)) (hF : ∀ i, ∀ᵐ x ∂μ i, F i x = g ⟨i,x⟩) :
    (∫⁻ z, ‖g z‖ₑ ^ 2 ∂measure μ) = ∑' i, ENNReal.ofReal (‖F i‖ ^ 2) := by
  rw [lintegral_eq_tsum (hg.eNorm.pow_const (2 : ℕ))]
  refine tsum_congr fun i => ?_
  rw [← integral_sq]
  apply lintegral_congr_ae
  filter_upwards [hF i] with x hx
  simp only [hx]

theorem slice_mem (f : Lp 𝕜 2 (measure μ)) (i : ι) :
    MemLp (fun x => f ⟨i,x⟩) 2 (μ i) :=
  ((Lp.memLp f).mono_measure
    (Measure.le_sum (fun j => (μ j).map (incl j)) i)).comp_of_map
      (measurable_mk i).aemeasurable

/-- L² restriction of a class to one summand. -/
def slice (f : Lp 𝕜 2 (measure μ)) (i : ι) : Lp 𝕜 2 (μ i) :=
  (slice_mem f i).toLp (fun x => f ⟨i,x⟩)

theorem slice_ae (f : Lp 𝕜 2 (measure μ)) (i : ι) :
    ∀ᵐ x ∂μ i, slice f i x = f ⟨i,x⟩ :=
  (slice_mem f i).coeFn_toLp

theorem slice_sq (f : Lp 𝕜 2 (measure μ)) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∑' i, ENNReal.ofReal (‖slice f i‖ ^ 2) :=
  (integral_sq f).symm.trans
    (integral_sq_eq_tsum f (Lp.stronglyMeasurable f) (slice f) (slice_ae f))

theorem slice_summable (f : Lp 𝕜 2 (measure μ)) :
    Summable (fun i => ‖slice f i‖ ^ 2) := by
  have h := ENNReal.summable_toReal
    (f := fun i => ENNReal.ofReal (‖slice f i‖ ^ 2))
    (by rw [← slice_sq]; exact ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

def restrict (f : Lp 𝕜 2 (measure μ)) : lp (fun i => Lp 𝕜 2 (μ i)) 2 :=
  ⟨slice f, memℓp_gen (by simpa using slice_summable f)⟩

theorem restrict_norm (f : Lp 𝕜 2 (measure μ)) : ‖restrict f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  have hn : ‖restrict f‖ ^ 2 = ∑' i, ‖slice f i‖ ^ 2 := by
    simpa [restrict] using lp.norm_rpow_eq_tsum
      (by simp : 0 < (2 : ℝ≥0∞).toReal) (restrict f)
  rw [hn, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (slice_summable f), slice_sq]

/-- Assemble the chosen strongly measurable representatives. -/
def uncurry (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) (z : Σ _ : ι, X) : 𝕜 :=
  F z.1 z.2

theorem uncurry_stronglyMeasurable (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) :
    StronglyMeasurable (uncurry F) :=
  (measurable_iff.mpr (fun i => (Lp.stronglyMeasurable (F i)).measurable)).stronglyMeasurable

theorem uncurry_mem (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) :
    MemLp (uncurry F) 2 (measure μ) := by
  have hg := uncurry_stronglyMeasurable F
  have hs : Summable (fun i => ‖F i‖ ^ 2) := by
    simpa using F.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [integral_sq_eq_tsum _ hg F (fun _ => Filter.Eventually.of_forall fun _ => rfl)]
  exact hs.tsum_ofReal_lt_top

def assemble (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) : Lp 𝕜 2 (measure μ) :=
  (uncurry_mem F).toLp (uncurry F)

theorem assemble_ae (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) (i : ι) :
    ∀ᵐ x ∂μ i, assemble F ⟨i,x⟩ = F i x :=
  ae_iff.mp (uncurry_mem F).coeFn_toLp i

theorem assemble_restrict (f : Lp 𝕜 2 (measure μ)) : assemble (restrict f) = f := by
  apply Lp.ext
  apply ae_iff.mpr
  intro i
  filter_upwards [assemble_ae (restrict f) i, slice_ae f i] with x ha hs
  exact ha.trans hs

theorem restrict_assemble (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) : restrict (assemble F) = F := by
  refine lp.ext (funext fun i => Lp.ext ?_)
  filter_upwards [slice_ae (assemble F) i, assemble_ae F i] with x hs ha
  exact hs.trans ha

theorem restrict_add (f g : Lp 𝕜 2 (measure μ)) :
    restrict (f + g) = restrict f + restrict g := by
  refine lp.ext (funext fun i => Lp.ext ?_)
  filter_upwards [slice_ae (f + g) i, ae_iff.mp (Lp.coeFn_add f g) i, slice_ae f i,
    slice_ae g i, Lp.coeFn_add (slice f i) (slice g i)] with x h₁ h₂ h₃ h₄ h₅
  exact (h₁.trans h₂).trans ((congrArg₂ (· + ·) h₃.symm h₄.symm).trans h₅.symm)

theorem restrict_smul (c : 𝕜) (f : Lp 𝕜 2 (measure μ)) :
    restrict (c • f) = c • restrict f := by
  refine lp.ext (funext fun i => Lp.ext ?_)
  filter_upwards [slice_ae (c • f) i, ae_iff.mp (Lp.coeFn_smul c f) i, slice_ae f i,
    Lp.coeFn_smul c (slice f i)] with x h₁ h₂ h₃ h₄
  exact (h₁.trans h₂).trans ((congrArg (c • ·) h₃.symm).trans h₄.symm)

/-- Scalar L² of the arbitrary disjoint union equals the Hilbert direct sum. -/
def equiv (𝕜 : Type*) [RCLike 𝕜] (μ : ι → Measure X) :
    Lp 𝕜 2 (measure μ) ≃ₗᵢ[𝕜] lp (fun i => Lp 𝕜 2 (μ i)) 2 where
  toFun := restrict
  invFun := assemble
  left_inv := assemble_restrict
  right_inv := restrict_assemble
  map_add' := restrict_add
  map_smul' := restrict_smul
  norm_map' := restrict_norm

theorem equiv_apply_ae (f : Lp 𝕜 2 (measure μ)) (i : ι) :
    ∀ᵐ x ∂μ i, equiv 𝕜 μ f i x = f ⟨i,x⟩ :=
  slice_ae f i

theorem equiv_symm_apply_ae (F : lp (fun i => Lp 𝕜 2 (μ i)) 2) (i : ι) :
    ∀ᵐ x ∂μ i, (equiv 𝕜 μ).symm F ⟨i,x⟩ = F i x :=
  assemble_ae F i

end Damping.DirectSum
