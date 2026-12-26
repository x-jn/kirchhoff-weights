module

public import Weights.GlobalLimitStrong
public import Kirchhoff.PDE.Topology
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The global theorem with the Dirichlet operator in real L²

The four strong sine curves are transported by the inverse sine isometry.
The inverse quarter power is a bounded linear map on all of L². It
recovers the underlying displacement and velocity curves and gives their
graph-norm continuity. Testing the last derivative against any element
of the quarter-power domain gives the equation with the L² pivot.
-/

noncomputable section
namespace Kirchhoff.Weights

open Set Filter MeasureTheory Dirichlet
open scoped Topology lp RealInnerProductSpace

namespace Physical

theorem quarter_nonneg : (0:ℝ) ≤ 1 / 4 := by norm_num

def rootInv (y : H) : H := (diagonal_onto sineBasis quarter_nonneg y).choose

theorem rootInv_spec (y : H) : Power (1/4) (rootInv y) y :=
  (diagonal_onto sineBasis quarter_nonneg y).choose_spec.1

def inverseLinear : H →ₗ[ℝ] H where
  toFun := rootInv
  map_add' x y := (rootInv_spec _).injective ((rootInv_spec x).add (rootInv_spec y))
  map_smul' r x := (rootInv_spec _).injective ((rootInv_spec x).smul r)

/-- The bounded inverse of the quarter power, constructed from its graph. -/
def inverse : H →L[ℝ] H :=
  inverseLinear.mkContinuous 1 (by
    intro y
    rw [one_mul]
    exact (rootInv_spec y).norm_le quarter_nonneg)

theorem inverse_spec (y : H) : Power (1/4) (inverse y) y := rootInv_spec y

def fromSine : ℓ²(ℕ, ℝ) →L[ℝ] H := sineBasis.repr.symm.toLinearIsometry.toContinuousLinearMap

def toSine : H →L[ℝ] ℓ²(ℕ, ℝ) := sineBasis.repr.toLinearIsometry.toContinuousLinearMap

theorem fromSine_repr (z : ℓ²(ℕ, ℝ)) : sineBasis.repr (fromSine z) = z :=
  sineBasis.repr.apply_symm_apply _

theorem quarter_iff {x y : H} :
    Power (1/4) x y ↔ ∀ n, sineBasis.repr y n = Real.sqrt (freq n) * sineBasis.repr x n := by
  simp only [Power,Diagonal,show (2:ℝ) * (1/4) = 1/2 by norm_num,Real.sqrt_eq_rpow]

theorem half_iff {x y : H} :
    Power (1/2) x y ↔ ∀ n, sineBasis.repr y n = freq n * sineBasis.repr x n := by
  simp only [Power,Diagonal,show (2:ℝ) * (1/2) = 1 by norm_num,Real.rpow_one]

theorem div_sqrt (x : ℝ) (n : ℕ) :
    freq n * x / Real.sqrt (freq n) = Real.sqrt (freq n) * x := by
  rw [div_eq_iff (Real.sqrt_pos.mpr (freq_pos n)).ne',mul_right_comm,
    ← sq,Real.sq_sqrt (freq_pos n).le]

theorem ae_repr {x : H} {f : ℝ → ℝ} (he : x =ᵐ[stringMeasure] f) (n : ℕ) :
    sineBasis.repr x n = coeff f n := by
  rw [sineBasis_repr,StrongEvolution.coeff_eq_ae he]

end Physical

open Physical

/-- All seven curves take values in the actual real L² space.
R is the half power of the position, X and Y are the strong graph
coordinates, Q is the quarter power of U, and P is the inverse quarter
power of V. The derivative of P is the equation in the pivot dual. -/
structure PowerEvolution (U V R X Y Q P : ℝ → H) : Prop where
  powers : ∀ t ≥ 0, Power (1/2) (U t) (R t) ∧ Power (3/4) (U t) (X t) ∧
    Power (1/4) (V t) (Y t) ∧ Power (1/4) (U t) (Q t) ∧ Power (1/4) (P t) (V t)
  continuous : ContinuousOn U (Ici 0) ∧ ContinuousOn V (Ici 0) ∧
    ContinuousOn R (Ici 0) ∧ ContinuousOn X (Ici 0) ∧ ContinuousOn Y (Ici 0) ∧
    ContinuousOn Q (Ici 0) ∧ ContinuousOn P (Ici 0)
  displacement : ∀ t ≥ 0, HasDerivWithinAt U (V t) (Ici 0) t
  quarter : ∀ t ≥ 0, HasDerivWithinAt Q (Y t) (Ici 0) t
  dual : ∀ t ≥ 0, HasDerivWithinAt P ((-(1 + ‖R t‖ ^ 2)) • X t) (Ici 0) t

variable {U V R X Y Q P : ℝ → H} {u v : ℝ → ℝ → ℝ}

/-- The weak equation against every test vector in D(A^(1/4)). -/
theorem PowerEvolution.test (h : PowerEvolution U V R X Y Q P) (t : ℝ) (ht : 0 ≤ t)
    {z w : H} (hz : Power (1/4) z w) :
    HasDerivWithinAt (fun s => ⟪V s,z⟫) (-(1 + ‖R t‖ ^ 2) * ⟪X t,w⟫) (Ici 0) t := by
  have he (s : ℝ) (hs : 0 ≤ s) : ⟪V s,z⟫ = ⟪P s,w⟫ :=
    (h.powers s hs).2.2.2.2.symmetric hz
  have hp := (h.dual t ht).inner ℝ (hasDerivWithinAt_const t (Ici (0:ℝ)) w)
  rw [inner_zero_right,zero_add,real_inner_smul_left] at hp
  exact hp.congr he (he t ht)

theorem StrongEvolution.physical (hs : StrongEvolution u v) (he : StringEvolution u v) :
    ∃ U V R X Y Q P : ℝ → H, (∀ t ≥ 0, U t =ᵐ[stringMeasure] u t ∧ V t =ᵐ[stringMeasure] v t) ∧
      PowerEvolution U V R X Y Q P := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,cA,cB,cC,cD,dC,dD⟩ := hs
  let x := fromSine ∘ A
  let y := fromSine ∘ B
  let q := fromSine ∘ C
  let p := fromSine ∘ D
  let U := inverse ∘ q
  let V := inverse ∘ y
  let R := inverse ∘ x
  have hx (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      sineBasis.repr (x t) n = Real.sqrt (freq n) * (freq n * coeff (u t) n) := by
    simp only [x,Function.comp_apply,fromSine_repr,hA t ht]
  have hy (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      sineBasis.repr (y t) n = Real.sqrt (freq n) * coeff (v t) n := by
    simp only [y,Function.comp_apply,fromSine_repr,hB t ht]
  have hq (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      sineBasis.repr (q t) n = Real.sqrt (freq n) * coeff (u t) n := by
    simp only [q,Function.comp_apply,fromSine_repr,hC t ht,div_sqrt]
  have hu (t : ℝ) (ht : 0 ≤ t) : U t =ᵐ[stringMeasure] u t := by
    have hm := (he t ht).2.2.2.1
    have h : Power (1/4) (hm.toLp (u t)) (q t) := quarter_iff.mpr fun n => by
      rw [sineBasis_repr_toLp,hq t ht]
    rw [show U t = hm.toLp (u t) from (inverse_spec _).injective h]
    exact hm.coeFn_toLp
  have hv (t : ℝ) (ht : 0 ≤ t) : V t =ᵐ[stringMeasure] v t := by
    have hm := (he t ht).2.2.2.2.1
    have h : Power (1/4) (hm.toLp (v t)) (y t) := quarter_iff.mpr fun n => by
      rw [sineBasis_repr_toLp,hy t ht]
    rw [show V t = hm.toLp (v t) from (inverse_spec _).injective h]
    exact hm.coeFn_toLp
  have hr (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      sineBasis.repr (R t) n = freq n * coeff (u t) n := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (freq_pos n)).ne'
    exact ((quarter_iff.mp (inverse_spec (x t))) n).symm.trans (hx t ht n)
  have cx : ContinuousOn x (Ici 0) := fromSine.continuous.comp_continuousOn cA
  have cy : ContinuousOn y (Ici 0) := fromSine.continuous.comp_continuousOn cB
  have cq : ContinuousOn q (Ici 0) := fromSine.continuous.comp_continuousOn cC
  have cp : ContinuousOn p (Ici 0) := fromSine.continuous.comp_continuousOn cD
  have dq (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt q (y t) (Ici 0) t :=
    fromSine.hasFDerivAt.comp_hasDerivWithinAt t (dC t ht)
  refine ⟨U,V,R,x,y,q,p,fun t ht => ⟨hu t ht,hv t ht⟩,?_,?_,
    fun t ht => inverse.hasFDerivAt.comp_hasDerivWithinAt t (dq t ht),dq,?_⟩
  · intro t ht
    have h : Power (1/2) (U t) (R t) := half_iff.mpr fun n => by
      rw [ae_repr (hu t ht),hr t ht]
    refine ⟨h,?_,inverse_spec _,inverse_spec _,quarter_iff.mpr ?_⟩
    · rw [show (3:ℝ)/4 = 1/4 + 1/2 by norm_num]
      exact (inverse_spec _).comp h
    · intro n
      simp only [p,Function.comp_apply,fromSine_repr,hD t ht,ae_repr (hv t ht)]
      exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (freq_pos n)).ne').symm
  · exact ⟨inverse.continuous.comp_continuousOn cq,inverse.continuous.comp_continuousOn cy,
      inverse.continuous.comp_continuousOn cx,cx,cy,cq,cp⟩
  · intro t ht
    have hn : ‖R t‖ ^ 2 = ∑' n, (freq n * coeff (u t) n) ^ 2 := by
      rw [← (hasSum_repr_sq sineBasis (R t)).tsum_eq]
      simp only [hr t ht]
    rw [hn]
    exact (fromSine.hasFDerivAt.comp_hasDerivWithinAt t (dD t ht)).congr_deriv (map_smul _ _ _)

end Kirchhoff.Weights

