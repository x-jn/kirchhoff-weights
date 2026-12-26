module

public import Weights.DomainTests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth cutoffs on the positive side of a defining function

The offset by one makes the cutoff locally zero at every point on the
nonpositive side. All derivatives there vanish, independently of the
choice of a defining function outside the patch.
-/

@[expose] public section
noncomputable section
namespace Kirchhoff.Weights.Domains.TraceBoundary

open Set Filter Real
open scoped Topology ContDiff

variable {d : ℕ} {ρ ψ : Space d → ℝ}

def cut (ρ : Space d → ℝ) (m : ℕ) (x : Space d) : ℝ :=
  smoothTransition ((m:ℝ) * ρ x - 1)

theorem cut_smooth (hρ : ContDiff ℝ ∞ ρ) (m : ℕ) : ContDiff ℝ ∞ (cut ρ m) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul hρ).sub contDiff_const)

theorem cut_nhds_zero (hρ : Continuous ρ) (m : ℕ) {x : Space d} (hx : ρ x ≤ 0) :
    cut ρ m =ᶠ[𝓝 x] 0 := by
  have h : (m:ℝ) * ρ x < 1 := lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hx) zero_lt_one
  filter_upwards [((continuous_const.mul hρ).tendsto x).eventually (Iio_mem_nhds h)] with y hy
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))

theorem cut_limit {x : Space d} (hx : 0 < ρ x) :
    Tendsto (fun m => cut ρ m x) atTop (𝓝 1) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2 / ρ x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  apply Eq.symm
  apply smoothTransition.one_of_one_le
  have h := (div_le_iff₀ hx).mp (hk.trans (Nat.cast_le.mpr hm))
  linarith

theorem cut_direction (hρ : ContDiff ℝ ∞ ρ) (m : ℕ) (x : Space d) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i, partialD i (cut ρ m) x = r * partialD i ρ x := by
  have h := (((hρ.differentiable (by simp) x).hasFDerivAt).const_mul (m:ℝ)).sub_const 1
  let a := (m:ℝ) * ρ x - 1
  have hs : Differentiable ℝ smoothTransition :=
    (show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp)
  have hd := (hs a).hasDerivAt.comp_hasFDerivAt x h
  refine ⟨deriv smoothTransition a * m,
    mul_nonneg smoothTransition.monotone.deriv_nonneg (Nat.cast_nonneg m),?_⟩
  intro i
  change fderiv ℝ (smoothTransition ∘ (fun y => (m:ℝ) * ρ y - 1)) x (dir i) = _
  rw [hd.fderiv]
  change deriv smoothTransition a * ((m:ℝ) * partialD i ρ x) = _
  rw [mul_assoc]

theorem partial_mul (hρ : ContDiff ℝ ∞ ρ) (hψ : ContDiff ℝ ∞ ψ) (x : Space d) (i : Fin d) :
    partialD i (ρ * ψ) x = ρ x * partialD i ψ x + ψ x * partialD i ρ x := by
  have h := (hρ.differentiable (by simp) x).hasFDerivAt.mul
    (hψ.differentiable (by simp) x).hasFDerivAt
  unfold partialD
  rw [h.fderiv]
  rfl

end Kirchhoff.Weights.Domains.TraceBoundary
