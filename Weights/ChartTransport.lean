module

public import Weights.ChartTransportMean
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth transport along the radii of a normal chart

The zeroth coefficient uses the Euler primitive of c. To avoid a
division by the radial variable at the zero section, first integrate
the differential of c along a ray, then take its radial mean once
more. The higher coefficients are ordinary weighted radial means after
conjugation by the strictly positive zeroth coefficient.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {d : ℕ} {T : Set (Space d × Space d)} {z : Space d × Space d}
  {c f : Space d × Space d → ℝ}

namespace Radial

theorem mean_differential (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hc : ContDiffOn ℝ ∞ c T) (hz : z ∈ T) :
    mean 0 (fderiv ℝ c) z (0,z.2) = c z - c (z.1,0) := by
  let L (t : ℝ) := fderiv ℝ c (ray z t)
  have hm : MapsTo (ray z) (uIcc 0 1) T := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => hs z hz _ ht
  have hl : ContinuousOn L (uIcc 0 1) :=
    (hc.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn.comp
      (ray_continuous z).continuousOn hm
  have hd (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun s => c (ray z s)) (L t (0,z.2)) t := by
    have h := ((hc.contDiffAt (ho.mem_nhds (hm ht))).differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt t (ray_deriv z t)
  have hi : IntervalIntegrable (fun t => L t (0,z.2)) volume 0 1 :=
    (hl.clm_apply (continuousOn_const (c := ((0 : Space d),z.2)))).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simp only [mean,pow_zero,one_smul]
  have hiL : IntervalIntegrable L volume 0 1 := hl.intervalIntegrable
  change (∫ t in (0 : ℝ)..1, L t) (0,z.2) = _
  rw [ContinuousLinearMap.intervalIntegral_apply hiL]
  rw [ray_one,ray_zero] at h
  exact h

/-- A smooth primitive of c minus its value on the zero section for the
Euler vector field in the second coordinate. -/
def primitive (c : Space d × Space d → ℝ) (z : Space d × Space d) :=
  mean 0 (mean 0 (fderiv ℝ c)) z (0,z.2)

@[simp] theorem primitive_zero (c : Space d × Space d → ℝ) (x : Space d) :
    primitive c (x,0) = 0 := by
  change mean 0 (mean 0 (fderiv ℝ c)) (x,0) 0 = 0
  exact map_zero _

theorem primitive_smooth (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hc : ContDiffOn ℝ ∞ c T) : ContDiffOn ℝ ∞ (primitive c) T := by
  have hg := mean_smooth ho hs (hc.fderiv_of_isOpen (m := ∞) ho (by simp)) 0
  have hη : ContDiff ℝ ∞ (fun z : Space d × Space d => ((0 : Space d),z.2)) :=
    contDiff_const.prodMk contDiff_snd
  exact (mean_smooth ho hs hg 0).clm_apply hη.contDiffOn

theorem primitive_deriv (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hc : ContDiffOn ℝ ∞ c T) (hz : z ∈ T) :
    fderiv ℝ (primitive c) z (0,z.2) = c z - c (z.1,0) := by
  let g := mean 0 (fderiv ℝ c)
  let h := mean 0 g
  have hg : ContDiffOn ℝ ∞ g T :=
    mean_smooth ho hs (hc.fderiv_of_isOpen (m := ∞) ho (by simp)) 0
  have hh : ContDiffOn ℝ ∞ h T := mean_smooth ho hs hg 0
  have he : fderiv ℝ h z (0,z.2) + h z = g z := by
    simpa only [Nat.zero_add,Nat.cast_one,one_smul] using mean_deriv ho hs hg 0 hz
  have hη : HasDerivAt (fun r : ℝ => ((0 : Space d),(ray z r).2)) (0,z.2) 1 := by
    have hd := HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) (0 : Space d))
      ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
    rw [one_smul] at hd
    exact hd
  have hd := (along ho (primitive_smooth ho hs hc) hz).unique ((along ho hh hz).clm_apply hη)
  rw [ray_one] at hd
  exact hd.trans ((DFunLike.congr_fun he (0,z.2)).trans (mean_differential ho hs hc hz))

end Radial

open Radial

/-- The normalized positive amplitude, including smoothness on the zero
section. -/
theorem exists_transport_zero (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hc : ContDiffOn ℝ ∞ c T) (hc0 : ∀ x, (x,0) ∈ T → c (x,0) = 0) :
    ∃ A : Space d × Space d → ℝ, ContDiffOn ℝ ∞ A T ∧
      (∀ z ∈ T, 0 < A z) ∧ (∀ x, (x,0) ∈ T → A (x,0) = 1) ∧
      ∀ z ∈ T, 2 * fderiv ℝ A z (0,z.2) + c z * A z = 0 := by
  let A (z : Space d × Space d) := Real.exp (-primitive c z / 2)
  have hp := primitive_smooth ho hs hc
  have hA : ContDiffOn ℝ ∞ A T := (hp.neg.div_const 2).exp
  refine ⟨A,hA,fun _ _ => Real.exp_pos _,fun _ _ => by simp [A],?_⟩
  intro z hz
  have h0 : (z.1,0) ∈ T := by
    simpa only [zero_smul] using hs z hz 0 (left_mem_Icc.mpr zero_le_one)
  have hA' : HasDerivAt (fun t => A (ray z t))
      (A (ray z 1) * (-fderiv ℝ (primitive c) z (0,z.2) / 2)) 1 :=
    ((along ho hp hz).neg.div_const 2).exp
  have hd := (along ho hA hz).unique hA'
  rw [ray_one,primitive_deriv ho hs hc hz,hc0 _ h0,sub_zero] at hd
  rw [hd]
  ring

/-- For a positive order j the source need not vanish on the zero
section. The factor t^(j−1) in the mean is a nonnegative integer power. -/
theorem exists_transport_succ (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hc : ContDiffOn ℝ ∞ c T) (hc0 : ∀ x, (x,0) ∈ T → c (x,0) = 0)
    {j : ℕ} (hj : 0 < j) (hf : ContDiffOn ℝ ∞ f T) :
    ∃ A : Space d × Space d → ℝ, ContDiffOn ℝ ∞ A T ∧
      ∀ z ∈ T, 2 * fderiv ℝ A z (0,z.2) + (c z + 2*(j : ℝ)) * A z = f z := by
  cases j with
  | zero => exact False.elim ((lt_irrefl 0) hj)
  | succ n =>
    obtain ⟨A,hA,hpos,_,hEq⟩ := exists_transport_zero ho hs hc hc0
    let g := fun z => f z / A z
    let B := mean n g
    have hg : ContDiffOn ℝ ∞ g T := hf.div hA (fun z hz => (hpos z hz).ne')
    have hB : ContDiffOn ℝ ∞ B T := mean_smooth ho hs hg n
    let U := fun z => A z * B z / 2
    have hU : ContDiffOn ℝ ∞ U T := (hA.mul hB).div_const 2
    refine ⟨U,hU,?_⟩
    intro z hz
    have hd := (along ho hU hz).unique (((along ho hA hz).mul (along ho hB hz)).div_const 2)
    rw [ray_one] at hd
    have hb : fderiv ℝ B z (0,z.2) + ((n+1 : ℕ) : ℝ) * B z = f z / A z :=
      mean_deriv ho hs hg n hz
    rw [hd]
    change _ + (c z + 2 * ((n+1 : ℕ) : ℝ)) * (A z * B z / 2) = _
    calc
      _ = (2 * fderiv ℝ A z (0,z.2) + c z * A z) * B z / 2 +
          A z * (fderiv ℝ B z (0,z.2) + ((n+1 : ℕ) : ℝ) * B z) := by ring
      _ = f z := by rw [hEq z hz,hb,zero_mul,zero_div,zero_add,mul_div_cancel₀ _ (hpos z hz).ne']

end Kirchhoff.Weights.Domains.Chart

