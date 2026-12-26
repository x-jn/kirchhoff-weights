module

public import Damping.Statement
public import Damping.UniquenessKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# A closed existence and uniqueness test on the full zero spectrum

A measurable nonnegative damping rate may be unbounded and may vanish
on an arbitrary set. The law does not occur in the equation on this
subspace, and no regularity of that law is assumed.
-/

noncomputable section
namespace Damping.Local.NullFlow

open MeasureTheory Set Filter
open scoped Topology

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {ν : Measure Y} {g : Y → ℝ} {x z : Y → E}

def factor (d t : ℝ) := Real.exp (-(2*d) * t)
def primitive (d t : ℝ) := ∫ s in (0:ℝ)..t, factor d s

theorem factor_bound {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) : ‖factor d t‖ ≤ 1 := by
  rw [factor, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht

theorem primitive_bound {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) : ‖primitive d t‖ ≤ t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t)
    (C := 1) (f := factor d) (by
      intro s hs
      rw [uIoc_of_le ht] at hs
      exact factor_bound hd hs.1.le)
  simpa only [primitive, one_mul, sub_zero, abs_of_nonneg ht] using h

def U (g : Y → ℝ) (x z : Y → E) (t : ℝ) (y : Y) := x y + primitive (g y) t • z y
def V (g : Y → ℝ) (z : Y → E) (t : ℝ) (y : Y) := factor (g y) t • z y

omit [MeasurableSpace Y] in
theorem modal (g : Y → ℝ) (x z : Y → E) (c : ℝ → ℝ) (y : Y) :
    IsModal (Ici 0) 0 0 (g y) c (x y) (z y) (fun t => U g x z t y) (fun t => V g z t y) := by
  have hc : Continuous (factor (g y)) := by unfold factor; fun_prop
  refine ⟨by simp [U, primitive], by simp [V, factor], ?_, ?_⟩
  · intro t _
    have hd : HasDerivAt (primitive (g y)) (factor (g y) t) t :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact ((hd.smul_const (z y)).const_add (x y)).hasDerivWithinAt
  intro t _
  have h := (((hasDerivAt_id t).const_mul (-(2 * g y))).exp).smul_const (z y)
  simpa [V, factor, smul_smul, mul_comm] using (h.hasDerivWithinAt (s := Ici 0))

theorem domain (h₀ : InDomain ν (fun _ => 0) x z) (hg : Measurable g)
    (hp : ∀ y, 0 ≤ g y) {t : ℝ} (ht : 0 ≤ t) :
    InDomain ν (fun _ => 0) (U g x z t) (V g z t) := by
  have hf : Continuous (fun d => factor d t) := by unfold factor; fun_prop
  have hi : Continuous (fun d => primitive d t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := factor) (by unfold Function.uncurry factor; fun_prop) 0 t
  have hm : AEStronglyMeasurable (U g x z t) ν :=
    h₀.measU.add ((hi.measurable.comp hg).aestronglyMeasurable.smul h₀.measV)
  have hn : AEStronglyMeasurable (V g z t) ν :=
    (hf.measurable.comp hg).aestronglyMeasurable.smul h₀.measV
  have hz : Integrable (fun y => ‖z y‖ ^ 2) ν := by simpa [density] using h₀.weighted
  refine ⟨hm,hn,?_,?_⟩
  · apply ((h₀.disp.const_mul 2).add (hz.const_mul (2*t^2))).mono' (hm.norm.pow 2)
    refine Eventually.of_forall fun y => ?_
    change ‖‖U g x z t y‖^2‖ ≤ 2*‖x y‖^2 + 2*t^2*‖z y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : ‖U g x z t y‖ ≤ ‖x y‖ + t*‖z y‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (primitive_bound (hp y) ht) (norm_nonneg _)
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg (‖x y‖-t*‖z y‖)]
  simp [density]
  apply hz.mono' (hn.norm.pow 2)
  refine Eventually.of_forall fun y => ?_
  change ‖‖V g z t y‖ ^ 2‖ ≤ ‖z y‖ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [V,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_bound (hp y) ht)

private theorem uniform_sub {a b R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (z : E) :
    ‖a • z - b • z‖ ^ 2 ≤ 4 * R ^ 2 * ‖z‖ ^ 2 := by
  rw [← sub_smul, norm_smul, mul_pow]
  have he := (norm_sub_le a b).trans (add_le_add ha hb)
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq
    (by ring)) (sq_nonneg _)

theorem solution (h₀ : InDomain ν (fun _ => 0) x z) (hg : Measurable g)
    (hp : ∀ y, 0 ≤ g y) (m : ℝ → ℝ) :
    IsSolution ν (fun _ => 0) g m (Ici 0) 0 x z (U g x z) (V g z) := by
  refine ⟨mem_Ici.mpr le_rfl,fun _ ht => domain h₀ hg hp ht,?_,Eventually.of_forall (modal _ _ _ _)⟩
  intro t ht
  let D := fun s y => ‖U g x z s y - U g x z t y‖ ^ 2 + ‖V g z s y - V g z t y‖ ^ 2
  let R := fun y => (4*(t+1)^2 + 4) * ‖z y‖^2
  have hR : Integrable R ν := by
    have hz : Integrable (fun y => ‖z y‖ ^ 2) ν := by simpa [density] using h₀.weighted
    exact hz.const_mul _
  have hm : ∀ᶠ s in 𝓝[Ici 0] t, AEStronglyMeasurable (D s) ν := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := domain h₀ hg hp hs
    have k := domain h₀ hg hp ht
    exact ((h.measU.sub k.measU).norm.pow 2).add ((h.measV.sub k.measV).norm.pow 2)
  have hb : ∀ᶠ s in 𝓝[Ici 0] t, ∀ᵐ y ∂ν, ‖D s y‖ ≤ R y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (lt_add_one t))] with s hs hst
    refine Eventually.of_forall fun y => ?_
    have hu := uniform_sub ((primitive_bound (hp y) hs).trans hst)
      ((primitive_bound (hp y) ht).trans (lt_add_one t).le) (z y)
    have hv := uniform_sub (factor_bound (hp y) hs) (factor_bound (hp y) ht) (z y)
    unfold D R
    rw [Real.norm_of_nonneg (by positivity)]
    simpa [U, V, add_mul] using add_le_add hu hv
  have hc : ∀ᵐ y ∂ν, Tendsto (fun s => D s y) (𝓝[Ici 0] t) (𝓝 0) := by
    refine Eventually.of_forall fun y => ?_
    have h := modal g x z (fun _ => 0) y
    have hu := ((h.du t ht).continuousWithinAt.tendsto.sub_const (U g x z t y)).norm.pow 2
    have hv := ((h.dv t ht).continuousWithinAt.tendsto.sub_const (V g z t y)).norm.pow 2
    simpa [D] using hu.add hv
  simpa [density,D] using
    (tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ)) R hm hb hR hc)

/-- No conditions on the Kirchhoff law are needed for the pure kernel.
Uniqueness follows by the explicit formula on a common full measure set. -/
theorem globally (h₀ : InDomain ν (fun _ => 0) x z) (hg : Measurable g)
    (hp : ∀ y, 0 ≤ g y) (m : ℝ → ℝ) :
    Damping.GloballySolvable ν (fun _ => 0) g m x z := by
  refine ⟨_,_,solution h₀ hg hp m,?_⟩
  intro J hJ u v h
  filter_upwards [h.kernel hJ] with y hy t ht ht₀
  obtain ⟨hu,hv⟩ := hy rfl t ht ht₀
  simpa only [U,V,primitive,factor,sub_zero] using And.intro hu.symm hv.symm

end Damping.Local.NullFlow
