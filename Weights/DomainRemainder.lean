module

public import Weights.DomainProfile
public import Weights.DomainCone
public import Weights.KernelSmooth
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Regularity of the integrated remainder

The exponent left after scaling the volume-element factor can be made
larger than any prescribed finite differentiation order.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENat

variable {d n k : ℕ} {Ω : Set (Space d)}

def weightedKernel (θ : Profile) (n : ℕ) (p : ℝ × Space d × Space d) : ℝ :=
  cone (2*n+1-d) (fun z : Space d => θ.f (‖z‖ ^ 2)) (p.1, p.2.2 - p.2.1)

theorem weightedKernel_eq (θ : Profile) (hn : d ≤ 2*n+1) {r : ℝ} (hr : 0 < r)
    (x y : Space d) :
    weightedKernel θ n (r,x,y) = r ^ (2*n+1) * kernel θ r x y := by
  simp only [weightedKernel, cone, ite_eq_left hr, kernel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), smul_eq_mul, mul_pow, inv_pow]
  rw [pow_sub₀ _ hr.ne' hn, mul_assoc, div_eq_mul_inv, mul_comm (r ^ 2)⁻¹]

theorem weightedKernel_zero (θ : Profile) (n : ℕ) (r : ℝ) (x y : Space d)
    (h : r ≤ ‖y - x‖) : weightedKernel θ n (r,x,y) = 0 := by
  simp only [weightedKernel, cone]
  split
  next hr =>
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    rw [θ.vanish _ (one_le_pow₀ ((one_le_div hr).mpr h)), smul_zero]
  next => rfl

theorem contDiff_weightedKernel (θ : Profile) (hn : k+d < 2*n+1) :
    ContDiff ℝ k (weightedKernel (d := d) θ n) := by
  let η : Space d → ℝ := fun z => θ.f (‖z‖ ^ 2)
  have he : η = kernel θ 1 (0 : Space d) := by funext y; simp [η, kernel]
  have hs : ContDiff ℝ ∞ η := he.symm ▸ kernel_smooth θ 1 (0 : Space d)
  have hc : HasCompactSupport η := by
    rw [he]
    exact (isCompact_closedBall 0 (1 : ℝ)).of_isClosed_subset (isClosed_tsupport _)
      (kernel_support θ zero_lt_one _)
  exact (contDiff_cone (k := k) (m := 2*n+1-d) (by omega) hs hc).comp
    (f := fun p : ℝ × Space d × Space d => (p.1,p.2.2 - p.2.1)) (by fun_prop)

def weightedAverage (θ : Profile) (n : ℕ) (u : H Ω) (x : Space d) (r : ℝ) : ℝ :=
  ∫ y, weightedKernel θ n (r,x,y) * u y ∂μ Ω

theorem weightedAverage_eq (θ : Profile) (hn : d ≤ 2*n+1) (u : H Ω)
    (x : Space d) {r : ℝ} (hr : 0 < r) :
    weightedAverage θ n u x r = r ^ (2*n+1) * average θ r x u := by
  rw [weightedAverage, average, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [weightedKernel_eq θ hn hr, mul_assoc])

theorem contDiff_weightedAverage (θ : Profile) (hn : k+d < 2*n+1) :
    ContDiff ℝ k (fun p : (H Ω × Space d) × ℝ => weightedAverage θ n p.1.1 p.1.2 p.2) := by
  exact contDiff_kernelPair (n := (k : ℕ∞)) _ (contDiff_weightedKernel θ hn) (weightedKernel_zero θ n)

theorem continuous_weightedAverage (θ : Profile) (hn : d < 2*n+1) (u : H Ω)
    (x : Space d) : Continuous (weightedAverage θ n u x) := by
  have h := contDiff_weightedAverage (Ω := Ω) θ (k := 0) (n := n) (by omega)
  exact h.continuous.comp (f := fun r : ℝ => ((u,x), r)) (continuous_const.prodMk continuous_id)

theorem contDiff_remainder (θ : Profile) (hn : k+d < 2*n+1) (R : ℝ) :
    ContDiff ℝ k (fun p : H Ω × Space d => ∫ r in (0 : ℝ)..R, weightedAverage θ n p.1 p.2 r) :=
  ContDiff.parametric_intervalIntegral (n := (k : ℕ∞)) (μ := volume)
    (contDiff_weightedAverage θ hn)

end Kirchhoff.Weights.Domains.Radial
