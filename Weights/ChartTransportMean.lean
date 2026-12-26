module

public import Weights.DomainTests
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Radial means with smooth dependence on both coordinates

The same construction applies to real-valued functions and to the
differential of a real function. The integration interval is fixed,
including the endpoint at which the tangent vector vanishes.
-/

noncomputable section
namespace Kirchhoff.Weights.Domains.Chart.Radial

open Set Filter MeasureTheory
open scoped ContDiff Topology ENat

variable {d : ℕ} {T : Set (Space d × Space d)} {z : Space d × Space d}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Space d × Space d → E}

def ray (z : Space d × Space d) (t : ℝ) : Space d × Space d := (z.1,t • z.2)

@[simp] theorem ray_one (z : Space d × Space d) : ray z 1 = z := by simp [ray]
@[simp] theorem ray_zero (z : Space d × Space d) : ray z 0 = (z.1,0) := by simp [ray]

theorem ray_deriv (z : Space d × Space d) (t : ℝ) : HasDerivAt (ray z) (0,z.2) t := by
  have h := HasDerivAt.prodMk (hasDerivAt_const t z.1) ((hasDerivAt_id' t).smul_const z.2)
  rw [one_smul] at h
  exact h

theorem ray_continuous (z : Space d × Space d) : Continuous (ray z) :=
  continuous_iff_continuousAt.mpr fun t => (ray_deriv z t).continuousAt

theorem along (ho : IsOpen T) (hg : ContDiffOn ℝ ∞ g T) (hz : z ∈ T) :
    HasDerivAt (fun t => g (ray z t)) (fderiv ℝ g z (0,z.2)) 1 := by
  have h : ray z 1 ∈ T := by simpa only [ray_one] using hz
  have hd := ((hg.contDiffAt (ho.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  have h' := hd.comp_hasDerivAt 1 (ray_deriv z 1)
  rw [ray_one] at h'
  exact h'

def mean (n : ℕ) (g : Space d × Space d → E) (z : Space d × Space d) : E :=
  ∫ t in (0 : ℝ)..1, t^n • g (ray z t)

theorem mean_smooth (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hg : ContDiffOn ℝ ∞ g T) (n : ℕ) : ContDiffOn ℝ ∞ (mean n g) T := by
  let F (z : Space d × Space d) (t : ℝ) := t^n • g (ray z t)
  have h : ContDiffOn ℝ ∞ (Function.uncurry F) (T ×ˢ uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hr : ContDiff ℝ ∞ (fun p : (Space d × Space d) × ℝ => ray p.1 p.2) :=
      contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)
    exact (contDiff_snd.pow n).contDiffOn.smul
      (hg.comp hr.contDiffOn (fun p hp => hs p.1 hp.1 p.2 hp.2))
  exact ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (⊤ : ℕ∞))
    (f := F) ho h

theorem rescale (n : ℕ) (g : Space d × Space d → E) (z : Space d × Space d) (r : ℝ) :
    r^(n+1) • mean n g (ray z r) = ∫ t in (0 : ℝ)..r, t^n • g (ray z t) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := 0) (b := 1) (fun t : ℝ => t^n • g (ray z t)) r
  rw [zero_mul,one_mul] at h
  rw [← h,mean,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [ray,smul_smul,mul_pow,pow_succ]
  rw [show r^n * r * t^n = r * (t^n * r^n) by ring]

variable [CompleteSpace E]

theorem mean_deriv (ho : IsOpen T)
    (hs : ∀ z ∈ T, ∀ t ∈ Icc (0 : ℝ) 1, (z.1,t • z.2) ∈ T)
    (hg : ContDiffOn ℝ ∞ g T) (n : ℕ) (hz : z ∈ T) :
    fderiv ℝ (mean n g) z (0,z.2) + ((n+1 : ℕ) : ℝ) • mean n g z = g z := by
  let f (t : ℝ) := t^n • g (ray z t)
  let U := ray z ⁻¹' T
  have hu : IsOpen U := ho.preimage (ray_continuous z)
  have h₁ : (1 : ℝ) ∈ U := by simpa only [U,mem_preimage,ray_one] using hz
  have hf : ContinuousOn f U := (continuous_id.pow n).continuousOn.smul
    (hg.continuousOn.comp (ray_continuous z).continuousOn (fun _ h => h))
  have hi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf.mono (fun _ ht => hs z hz _ ht)
  have hd : HasDerivAt (fun r : ℝ => ∫ t in (0 : ℝ)..r, f t) (f 1) 1 :=
    intervalIntegral.integral_hasDerivAt_right hi (hf.stronglyMeasurableAtFilter hu _ h₁)
      (hf.continuousAt (hu.mem_nhds h₁))
  have hd' : HasDerivAt (fun r : ℝ => r^(n+1) • mean n g (ray z r)) (f 1) 1 :=
    hd.congr_of_eventuallyEq (Eventually.of_forall (rescale n g z))
  have hm := along ho (mean_smooth ho hs hg n) hz
  have heq := (((hasDerivAt_id' (1 : ℝ)).fun_pow (n+1)).fun_smul hm).unique hd'
  simpa only [f,ray_one,one_pow,mul_one,one_smul] using heq

end Kirchhoff.Weights.Domains.Chart.Radial

