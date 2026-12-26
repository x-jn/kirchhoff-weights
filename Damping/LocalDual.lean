module

public import Damping.LocalMotionUnique
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# The velocity graph space and its pivot dual

Taking the square root of one plus frequency identifies the graph of
the quarter-power with an ordinary L² space. Its continuous dual is
represented using the reciprocal multiplier. The test pairing is the
unweighted real Hilbert inner product, also for complex spectral fibres
viewed as real spaces.
-/

noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Damping.Local.Quarter

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ} {z f : Y → E}
  {Z : Lp E 2 ν}

/-- A graph-space vector in isometric L² coordinates. -/
def Primal (ω : Y → ℝ) (z : Y → E) (Z : Lp E 2 ν) : Prop :=
  ⇑Z =ᵐ[ν] (fun y => Real.sqrt (1 + ω y) • z y)

theorem primal_surjective (hω : ∀ y, 0 ≤ ω y) (Z : Lp E 2 ν) :
    ∃ z : Y → E, Primal ω z Z := by
  refine ⟨fun y => minusQuarter (ω y) • Z y, Eventually.of_forall fun y => ?_⟩
  change Z y = Real.sqrt (1 + ω y) • minusQuarter (ω y) • Z y
  rw [smul_smul, (Motion.minusQuarter_properties (hω y)).2.2, one_smul]

/-- Exactly the vectors in L² whose quarter-power is in L² can be
represented in the graph coordinates. -/
theorem primal_iff (hmω : Measurable ω) (hω : ∀ y, 0 ≤ ω y) :
    (∃ Z : Lp E 2 ν, Primal ω z Z) ↔
    MemLp z 2 ν ∧ MemLp (fun y => Real.sqrt (ω y) • z y) 2 ν := by
  have hp : Measurable (fun y => Real.sqrt (1 + ω y)) :=
    (measurable_const.add hmω : Measurable (fun y => 1 + ω y)).sqrt
  constructor
  · rintro ⟨Z, hZ⟩
    have hmz : AEStronglyMeasurable z ν := by
      apply (hp.inv.aestronglyMeasurable.smul (Lp.memLp Z).aestronglyMeasurable).congr
      filter_upwards [hZ] with y hy
      change minusQuarter (ω y) • Z y = z y
      rw [hy, smul_smul, mul_comm, (Motion.minusQuarter_properties (hω y)).2.2, one_smul]
    refine ⟨(Lp.memLp Z).mono hmz ?_,
      (Lp.memLp Z).mono (hmω.sqrt.aestronglyMeasurable.smul hmz) ?_⟩
    · filter_upwards [hZ] with y hy
      rw [hy, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (hω y)))
    · filter_upwards [hZ] with y hy
      simp only [hy, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)
  · rintro ⟨hz, hq⟩
    have hm : MemLp (fun y => Real.sqrt (1 + ω y) • z y) 2 ν := by
      apply (hz.norm.add hq.norm).mono' (hp.aestronglyMeasurable.smul hz.aestronglyMeasurable)
      refine Eventually.of_forall fun y => ?_
      have hy : Real.sqrt (1 + ω y) ≤ 1 + Real.sqrt (ω y) := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith only [Real.sq_sqrt (hω y), Real.sqrt_nonneg (ω y)]⟩
      change ‖Real.sqrt (1 + ω y) • z y‖ ≤ ‖z y‖ + ‖Real.sqrt (ω y) • z y‖
      simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hy (norm_nonneg (z y))).trans_eq (by ring)
    exact ⟨hm.toLp _, hm.coeFn_toLp⟩

theorem Primal.norm_sq (h : Primal ω z Z) (hω : ∀ y, 0 ≤ ω y) :
    Integrable (fun y => (1 + ω y) * ‖z y‖ ^ 2) ν ∧
      ‖Z‖ ^ 2 = ∫ y, (1 + ω y) * ‖z y‖ ^ 2 ∂ν := by
  have he : (fun y => ⟪Z y, Z y⟫) =ᵐ[ν] (fun y => (1 + ω y) * ‖z y‖ ^ 2) := by
    filter_upwards [h] with y hy
    rw [real_inner_self_eq_norm_sq, hy, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (hω y))]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) Z Z).congr he, integral_congr_ae he⟩

variable [CompleteSpace E] {A : StrongDual ℝ (Lp E 2 ν)}

/-- In the dual graph coordinates a functional is represented by a
possibly non-square-integrable acceleration. -/
def Dual (ω : Y → ℝ) (f : Y → E) (A : StrongDual ℝ (Lp E 2 ν)) : Prop :=
  ⇑((InnerProductSpace.toDual ℝ _).symm A) =ᵐ[ν] (fun y => minusQuarter (ω y) • f y)

theorem dual_surjective (hω : ∀ y, 0 ≤ ω y) (A : StrongDual ℝ (Lp E 2 ν)) :
    ∃ f : Y → E, Dual ω f A := by
  let X := (InnerProductSpace.toDual ℝ _).symm A
  refine ⟨fun y => Real.sqrt (1 + ω y) • X y, Eventually.of_forall fun y => ?_⟩
  change X y = minusQuarter (ω y) • Real.sqrt (1 + ω y) • X y
  rw [smul_smul, mul_comm, (Motion.minusQuarter_properties (hω y)).2.2, one_smul]

theorem Dual.norm_sq (h : Dual ω f A) (hω : ∀ y, 0 ≤ ω y) :
    Integrable (fun y => ‖f y‖ ^ 2 / (1 + ω y)) ν ∧
      ‖A‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 / (1 + ω y) ∂ν := by
  let X := (InnerProductSpace.toDual ℝ _).symm A
  have hX : ‖X‖ = ‖A‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
  have he : (fun y => ⟪X y, X y⟫) =ᵐ[ν] (fun y => ‖f y‖ ^ 2 / (1 + ω y)) := by
    change ⇑X =ᵐ[ν] (fun y => minusQuarter (ω y) • f y) at h
    filter_upwards [h] with y hy
    rw [real_inner_self_eq_norm_sq, hy, norm_smul,
      Real.norm_of_nonneg (Motion.minusQuarter_properties (hω y)).1.le,
      mul_pow, minusQuarter, inv_pow, Real.sq_sqrt (add_nonneg zero_le_one (hω y)),
      div_eq_mul_inv, mul_comm]
  rw [← hX, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) X X).congr he, integral_congr_ae he⟩

/-- Testing uses the unweighted pivot product, also at zero frequency. -/
theorem Dual.pair (h : Dual ω f A) (hZ : Primal ω z Z) (hω : ∀ y, 0 ≤ ω y) :
    Integrable (fun y => ⟪f y, z y⟫) ν ∧ A Z = ∫ y, ⟪f y, z y⟫ ∂ν := by
  let X := (InnerProductSpace.toDual ℝ _).symm A
  have he : (fun y => ⟪X y, Z y⟫) =ᵐ[ν] (fun y => ⟪f y, z y⟫) := by
    change ⇑X =ᵐ[ν] (fun y => minusQuarter (ω y) • f y) at h
    filter_upwards [h, hZ] with y hy hz
    rw [hy, hz, real_inner_smul_right, real_inner_smul_left, ← mul_assoc,
      (Motion.minusQuarter_properties (hω y)).2.2, one_mul]
  have hx : A Z = ⟪X, Z⟫ := InnerProductSpace.toDual_symm_apply.symm
  rw [hx, L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) X Z).congr he, integral_congr_ae he⟩

/-- All graph tests determine the dual vector. The explicit integrability
condition on the acceleration also works without a semifiniteness
hypothesis on the ambient measure. -/
theorem dual_iff (hω : ∀ y, 0 ≤ ω y) :
    Dual ω f A ↔
      MemLp (fun y => minusQuarter (ω y) • f y) 2 ν ∧
        ∀ (z : Y → E) (Z : Lp E 2 ν), Primal ω z Z →
          Integrable (fun y => ⟪f y, z y⟫) ν ∧ A Z = ∫ y, ⟪f y, z y⟫ ∂ν := by
  constructor
  · intro h
    exact ⟨MemLp.ae_eq (f := ⇑((InnerProductSpace.toDual ℝ _).symm A)) h (Lp.memLp _),
      fun _ _ hZ => h.pair hZ hω⟩
  · rintro ⟨hm, hp⟩
    let B := InnerProductSpace.toDual ℝ _ (hm.toLp _)
    have hB : Dual ω f B := by
      unfold Dual B
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact hm.coeFn_toLp
    have he : A = B := by
      apply ContinuousLinearMap.ext
      intro Z
      obtain ⟨z, hz⟩ := primal_surjective hω Z
      exact (hp _ _ hz).2.trans (hB.pair hz hω).2.symm
    rw [he]
    exact hB

end Damping.Local.Quarter
