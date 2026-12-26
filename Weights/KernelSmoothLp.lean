module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Localizing a continuous kernel inside an arbitrary L² space

Extension by zero from a compact set of finite measure is a bounded
linear map from the supremum norm to L². No finiteness of the ambient
measure is assumed. The compact set may cross the boundary of the domain.
-/

@[expose] public section
noncomputable section

namespace Kirchhoff.Weights.KernelSmooth

open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {X : Type*} [TopologicalSpace X] {s : Set X}

open Classical in
def extendZero (f : C(↥s, ℝ)) (x : X) : ℝ :=
  if hx : x ∈ s then f ⟨x, hx⟩ else 0

variable [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}

theorem measurable_extendZero (hs : MeasurableSet s) (f : C(↥s, ℝ)) :
    Measurable (extendZero f) := by
  classical
  exact f.continuous.measurable.dite (g := fun _ => 0) measurable_const hs

variable [CompactSpace s]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem norm_extendZero_le (f : C(↥s, ℝ)) (x : X) :
    ‖extendZero f x‖ ≤ ‖f‖ * ‖s.indicator (fun _ => (1 : ℝ)) x‖ := by
  by_cases hx : x ∈ s
  · simpa [extendZero, hx] using f.norm_coe_le_norm ⟨x, hx⟩
  · simp [extendZero, hx]

theorem memLp_extendZero (hs : MeasurableSet s) (hν : ν s ≠ ∞) (f : C(↥s, ℝ)) :
    MemLp (extendZero f) 2 ν :=
  (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (.inr hν)).of_le_mul
    (c := ‖f‖) (measurable_extendZero hs f).aestronglyMeasurable
    (Eventually.of_forall (norm_extendZero_le f))

def localClass (hs : MeasurableSet s) (hν : ν s ≠ ∞) (f : C(↥s, ℝ)) :
    Lp ℝ 2 ν := (memLp_extendZero hs hν f).toLp _

theorem localClass_ae (hs : MeasurableSet s) (hν : ν s ≠ ∞) (f : C(↥s, ℝ)) :
    ⇑(localClass hs hν f) =ᵐ[ν] extendZero f :=
  (memLp_extendZero hs hν f).coeFn_toLp

def localLinear (hs : MeasurableSet s) (hν : ν s ≠ ∞) :
    C(↥s, ℝ) →ₗ[ℝ] Lp ℝ 2 ν where
  toFun := localClass hs hν
  map_add' f g := by
    apply Lp.ext
    filter_upwards [localClass_ae hs hν (f + g), localClass_ae hs hν f, localClass_ae hs hν g,
      Lp.coeFn_add (localClass hs hν f) (localClass hs hν g)] with x h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    by_cases hx : x ∈ s <;> simp [extendZero, hx]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [localClass_ae hs hν (a • f), localClass_ae hs hν f,
      Lp.coeFn_smul a (localClass hs hν f)] with x h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
    by_cases hx : x ∈ s <;> simp [extendZero, hx]

/-- Norm control is by the L² norm of the indicator of the compact set. -/
def localL2 (hs : MeasurableSet s) (hν : ν s ≠ ∞) :
    C(↥s, ℝ) →L[ℝ] Lp ℝ 2 ν :=
  (localLinear hs hν).mkContinuous ‖indicatorConstLp 2 hs hν (1 : ℝ)‖ (by
    intro f
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hi : ⇑(indicatorConstLp 2 hs hν (1 : ℝ)) =ᵐ[ν] s.indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [localClass_ae hs hν f, hi] with x hx hi'
    change ‖localClass hs hν f x‖ ≤ _
    rw [hx, hi']
    exact norm_extendZero_le f x)

theorem localL2_ae (hs : MeasurableSet s) (hν : ν s ≠ ∞) (f : C(↥s, ℝ)) :
    ⇑(localL2 hs hν f) =ᵐ[ν] extendZero f := localClass_ae hs hν f

theorem localL2_pair (hs : MeasurableSet s) (hν : ν s ≠ ∞) (f : C(↥s, ℝ))
    (u : Lp ℝ 2 ν) (g : X → ℝ) (hin : ∀ k : s, f k = g k)
    (hout : ∀ y ∉ s, g y = 0) :
    inner ℝ (localL2 hs hν f) u = ∫ y, g y * u y ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [localL2_ae hs hν f] with y hy
  rw [Real.inner_apply, hy]
  by_cases hm : y ∈ s
  · simp only [extendZero, dite_eq_left hm, hin]
  · simp [extendZero, hm, hout y hm]

end Kirchhoff.Weights.KernelSmooth
