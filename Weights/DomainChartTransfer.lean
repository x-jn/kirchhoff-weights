module

public import Weights.DomainPatchScale
public import Weights.DomainPatchAverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transfer to the next operator power in a chart
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {ν : Measure (Space d)}

private theorem integrate_identity {A D F L B : Space d → ℝ} {l r : ℝ}
    (ha : Integrable A ν) (hd : Integrable D ν) (hf : Integrable F ν)
    (hl : Integrable L ν) (hb : Integrable B ν)
    (he : ∀ y, D y + l * A y = r⁻¹ * F y + (r/2) * (L y - B y)) :
    (∫ y, D y ∂ν) + l * (∫ y, A y ∂ν) =
      r⁻¹ * (∫ y, F y ∂ν) + (r/2) * ((∫ y, L y ∂ν) - ∫ y, B y ∂ν) := by
  have hsub : Integrable (fun y => L y - B y) ν := hl.sub hb
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hl hb,
    ← integral_const_mul, ← integral_add hd (ha.const_mul _),
    ← integral_add (hf.const_mul _) (hsub.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall he)

variable {G : Space d → Space d →L[ℝ] Space d} {b : Space d → Space d}
  {V : Set (Space d)} {a x : Space d} {R : Radial G V a} (P : Patch R)
  {A F : Space d × Space d → ℝ} {r : ℝ} {j : ℕ} {u : ℕ → Lp ℝ 2 ν}

theorem avg_equation (hν : ν P.K ≠ ⊤) (ho : IsOpen V) (hg : ContDiffOn ℝ ∞ G V)
    (hb : ContDiffOn ℝ ∞ b V) (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (ha : ContDiffOn ℝ ∞ A R.D) (hf : ContDiffOn ℝ ∞ F R.D)
    (hsource : ∀ z ∈ R.D, R.source b j A z = F z)
    (θ : Shape) (hr : 0 < r) (hr' : r ≤ P.radius) (hx : x ∈ P.U)
    (hu : WeakTower ν V G b u) :
    P.avgDerivative A θ (u 0) x r + (2*(j : ℝ)/r) * P.avg A θ (u 0) x r =
      r⁻¹ * P.avg F θ (u 0) x r + (r/2) *
        (P.avg (applyY G b A) θ.primitive (u 0) x r - P.avg A θ.primitive (u 1) x r) := by
  let φ := P.test ha θ.primitive hr x
  have hw : P.avg A θ.primitive (u 1) x r =
      ∫ y, expression G b (P.kernel A θ.primitive r x) y * u 0 y ∂ν := hu 0 φ
  have hL := smooth_applyY R.open_D R.sub_D hg hb ha
  have hi : Integrable (fun y => expression G b (P.kernel A θ.primitive r x) y * u 0 y) ν := by
    refine P.integrable_pair hν (u 0) (smooth_expression ho hg hb φ).continuous ?_
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (mt (fun h =>
      P.kernel_support _ _ _ _ (expression_support G b φ.f h)) hy)
  rw [hw]
  refine integrate_identity (P.integrable_kernel hν ha θ hr x (u 0))
    (P.integrable_kernelDerivative hν ha θ hr x (u 0))
    (P.integrable_kernel hν hf θ hr x (u 0))
    (P.integrable_kernel hν hL θ.primitive hr x (u 0)) hi ?_
  intro y
  rw [← mul_assoc _ (P.kernel A θ r x y), ← add_mul, P.kernel_equation hs ha hsource θ hr hr' hx]
  ring

/-- The source factor at order j, including the harmless j=0 convention. -/
def factor (j : ℕ) (r : ℝ) : ℝ := r ^ (2*j) / r

theorem factor_eq {j : ℕ} (hj : 0 < j) {r : ℝ} (hr : 0 < r) :
    factor j r = r ^ (2*j-1) := by
  rw [factor, div_eq_iff hr.ne', ← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem power_derivative (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s ^ n) (r ^ n * ((n : ℝ)/r)) r := by
  convert (hasDerivAt_id' r).pow n using 1
  cases n with
  | zero => simp
  | succ k =>
    simp only [pow_succ, Nat.succ_sub_one]
    field_simp

def sourceMean (j : ℕ) (A : Space d × Space d → ℝ)
    (u : Lp ℝ 2 ν) (x : Space d) (r : ℝ) : ℝ :=
  factor j r * P.avg A (Domains.Radial.profile j) u x r

theorem hasDerivAt_correction (hν : ν P.K ≠ ⊤) (ho : IsOpen V) (hg : ContDiffOn ℝ ∞ G V)
    (hb : ContDiffOn ℝ ∞ b V) (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (ha : ContDiffOn ℝ ∞ A R.D) (hf : ContDiffOn ℝ ∞ F R.D)
    (hsource : ∀ z ∈ R.D, R.source b j A z = F z)
    (hr : 0 < r) (hr' : r ≤ P.radius) (hx : x ∈ P.U) (hu : WeakTower ν V G b u) :
    HasDerivAt (fun s => s ^ (2*j) * P.avg A (Domains.Radial.profile j) (u 0) x s)
      (P.sourceMean j F (u 0) x r +
        (P.sourceMean (j+1) (applyY G b A) (u 0) x r - P.sourceMean (j+1) A (u 1) x r) / 2) r := by
  let θ := Domains.Radial.profile j
  have h := P.avg_equation hν ho hg hb hs ha hf hsource θ hr hr' hx hu
  have hd := (power_derivative (2*j) hr).mul (P.hasDerivAt_avg hν ha θ (u 0) x hr)
  convert hd using 1
  change factor j r * P.avg F θ (u 0) x r +
    (factor (j+1) r * P.avg (applyY G b A) θ.primitive (u 0) x r -
      factor (j+1) r * P.avg A θ.primitive (u 1) x r) / 2 = _
  rw [factor_eq (Nat.succ_pos j) hr, show 2*(j+1)-1 = 2*j+1 by omega,
    pow_succ, factor, Nat.cast_mul, Nat.cast_ofNat]
  rw [show P.avgDerivative A θ (u 0) x r = _ from eq_sub_of_add_eq h]
  ring

theorem source_integrable (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (j : ℕ) (u : Lp ℝ 2 ν) (x : Space d) (hr : 0 < r) (hr' : r ≤ P.radius) :
    IntervalIntegrable (P.sourceMean j A u x) volume r P.radius := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  rw [uIcc_of_le hr'] at hs
  have hs' := hr.trans_le hs.1
  exact (((continuousAt_id.pow (2*j)).div continuousAt_id hs'.ne').mul
    (P.hasDerivAt_avg hν ha (Domains.Radial.profile j) u x hs').continuousAt).continuousWithinAt

def tail (j : ℕ) (F : Space d × Space d → ℝ)
    (u : Lp ℝ 2 ν) (x : Space d) (r : ℝ) : ℝ :=
  ∫ s in r..P.radius, P.sourceMean j F u x s

theorem tail_eq (hν : ν P.K ≠ ⊤) (ho : IsOpen V) (hg : ContDiffOn ℝ ∞ G V)
    (hb : ContDiffOn ℝ ∞ b V) (hs : ∀ z ∈ V, ∀ u v, ⟪G z u,v⟫ = ⟪u,G z v⟫)
    (ha : ContDiffOn ℝ ∞ A R.D) (hf : ContDiffOn ℝ ∞ F R.D)
    (hsource : ∀ z ∈ R.D, R.source b j A z = F z)
    (hr : 0 < r) (hr' : r ≤ P.radius) (hx : x ∈ P.U) (hu : WeakTower ν V G b u) :
    P.tail j F (u 0) x r =
      P.radius ^ (2*j) * P.avg A (Domains.Radial.profile j) (u 0) x P.radius -
      (P.tail (j+1) (applyY G b A) (u 0) x r - P.tail (j+1) A (u 1) x r) / 2 -
      r ^ (2*j) * P.avg A (Domains.Radial.profile j) (u 0) x r := by
  have hL := smooth_applyY R.open_D R.sub_D hg hb ha
  have h₁ := P.source_integrable hν hf j (u 0) x hr hr'
  have h₂ := P.source_integrable hν hL (j+1) (u 0) x hr hr'
  have h₃ := P.source_integrable hν ha (j+1) (u 1) x hr hr'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := P.radius)
    (f := fun s => s ^ (2*j) * P.avg A (Domains.Radial.profile j) (u 0) x s)
    (f' := fun s => P.sourceMean j F (u 0) x s +
      (P.sourceMean (j+1) (applyY G b A) (u 0) x s - P.sourceMean (j+1) A (u 1) x s) / 2)
    (fun s hs' => by
      rw [uIcc_of_le hr'] at hs'
      exact P.hasDerivAt_correction hν ho hg hb hs ha hf hsource
        (hr.trans_le hs'.1) hs'.2 hx hu)
    (h₁.add ((h₂.sub h₃).div_const 2))
  rw [intervalIntegral.integral_add h₁ ((h₂.sub h₃).div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_sub h₂ h₃] at h
  unfold tail
  linarith

end Kirchhoff.Weights.Domains.Chart.Patch
