module

public import Weights.DomainPower
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Lowering an arbitrary nonnegative spectral exponent

For p ≤ q we recover A^p x by applying one bounded operator to
x + A^q x. This gives smooth dependence in time from a cofinal family
of real exponents, including exponents that need not be integral.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights

open Set
open scoped ContDiff unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {hA : IsSelfAdjoint A} {hn : OperatorNonnegative A}
  {p q : ℝ} {x y : E}

namespace SpectralLower

/-- Neither endpoint of the compactified spectrum creates a pole. -/
theorem denom_ne (hq : 0 ≤ q) (t : I) :
    shiftPower hq t + complementPower hq t ≠ 0 := by
  change (t : ℝ) ^ q + (1 - (t : ℝ)) ^ q ≠ 0
  rcases (t.property.1).eq_or_lt with h | h
  · rw [← h,sub_zero,Real.one_rpow]
    exact (add_pos_of_nonneg_of_pos (Real.rpow_nonneg le_rfl _) zero_lt_one).ne'
  · exact (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _)
      (Real.rpow_nonneg (sub_nonneg.mpr t.property.2) _)).ne'

def ratio (hp : 0 ≤ p) (hq : 0 ≤ q) : C(I,ℝ) :=
  ⟨fun t => complementPower hp t / (shiftPower hq t + complementPower hq t),
    (complementPower hp).continuous.div
      ((shiftPower hq).continuous.add (complementPower hq).continuous) (denom_ne hq)⟩

theorem ratio_mul (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ratio hp hq * (shiftPower hq + complementPower hq) = complementPower hp := by
  ext t
  exact div_mul_cancel₀ _ (denom_ne hq t)

def lower (hA : IsSelfAdjoint A) (hn : OperatorNonnegative A) (hp : 0 ≤ p)
    (hpq : p ≤ q) : E →L[ℝ] E :=
  (shiftedInverse_unit hA hn).calculus
    (shiftPower (sub_nonneg.mpr hpq) * ratio hp (hp.trans hpq))

theorem lower_apply (h : HasSpectralPower hA hn q x y) (hp : 0 ≤ p) (hpq : p ≤ q) :
    HasSpectralPower hA hn p x (lower hA hn hp hpq (x + y)) := by
  have hq := hp.trans hpq
  have h₁ : shiftPower hp * shiftPower (sub_nonneg.mpr hpq) = shiftPower hq := by
    ext t
    change (t : ℝ)^p * (t : ℝ)^(q-p) = (t : ℝ)^q
    rw [← Real.rpow_add_of_nonneg t.property.1 hp (sub_nonneg.mpr hpq),
      add_sub_cancel]
  let T := shiftedInverse_unit hA hn
  have hadd (f g : C(I,ℝ)) : T.calculus f x + T.calculus g x = T.calculus (f+g) x := by
    rw [map_add]
    rfl
  rw [hasSpectralPower_iff hA hn hq] at h
  rw [hasSpectralPower_iff hA hn hp,lower,← IsUnitOperator.calculus_prod,← mul_assoc,
    h₁,mul_comm,IsUnitOperator.calculus_prod,map_add,h,
    hadd,← IsUnitOperator.calculus_prod,ratio_mul]

end SpectralLower

theorem HasSpectralPower.lower (h : HasSpectralPower hA hn q x y)
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∃ z, HasSpectralPower hA hn p x z :=
  ⟨_,SpectralLower.lower_apply h hp hpq⟩

/-- Lower powers on smooth curves follow from the two strong curves
at exponents zero and q. -/
theorem smooth_lower_spectralPower {u v : ℝ → E} {J : Set ℝ}
    (hu : ContDiffOn ℝ ∞ u J) (hv : ContDiffOn ℝ ∞ v J)
    (h : ∀ t ∈ J, HasSpectralPower hA hn q (u t) (v t))
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∃ w : ℝ → E, ContDiffOn ℝ ∞ w J ∧
      ∀ t ∈ J, HasSpectralPower hA hn p (u t) (w t) :=
  ⟨fun t => SpectralLower.lower hA hn hp hpq (u t + v t),
    (SpectralLower.lower hA hn hp hpq).contDiff.contDiffOn.comp
      (hu.add hv) (mapsTo_univ _ _),
    fun t ht => SpectralLower.lower_apply (h t ht) hp hpq⟩

end Kirchhoff.Weights
