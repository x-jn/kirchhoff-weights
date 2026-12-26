module

public import Weights.DomainEvaluation
public import Weights.DomainPatchAverage

/-!
# Linear evaluation formulas for the chart averages
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Chart.Patch

open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff RealInnerProductSpace ENat

variable {d k m : ℕ} {G : Space d → Space d →L[ℝ] Space d}
  {V : Set (Space d)} {a : Space d} {R : Radial G V a} (P : Patch R)
  {A : Space d × Space d → ℝ} {r : ℝ} {ν : Measure (Space d)}

theorem avg_add (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) (hr : 0 < r) (x : Space d) (u v : Lp ℝ 2 ν) :
    P.avg A θ (u+v) x r = P.avg A θ u x r + P.avg A θ v x r := by
  rw [avg, avg, avg, ← integral_add (P.integrable_kernel hν ha θ hr x u)
    (P.integrable_kernel hν ha θ hr x v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with y hy
  rw [hy, Pi.add_apply, mul_add]

theorem avg_smul (A : Space d × Space d → ℝ) (θ : Shape) (r : ℝ)
    (x : Space d) (c : ℝ) (u : Lp ℝ 2 ν) :
    P.avg A θ (c • u) x r = c * P.avg A θ u x r := by
  rw [avg, avg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

def avgEval (k : ℕ) (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) (hr : 0 < r) : Evaluation ν k :=
  Evaluation.entry (fun p => P.avg A θ p.1 p.2 r)
    ((P.smooth_avg hν ha θ hr).of_le (by simp)) (P.avg_add hν ha θ hr) (P.avg_smul A θ r)

theorem scaledAvg_add (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (θ : Shape) {j : ℕ} (hj : d ≤ j) (x : Space d) (u v : Lp ℝ 2 ν) (r : ℝ) :
    P.scaledAvg (j-d) A θ (u+v) x r =
      P.scaledAvg (j-d) A θ u x r + P.scaledAvg (j-d) A θ v x r := by
  by_cases hr : 0 < r
  · rw [P.scaledAvg_eq A θ hj _ _ hr, P.scaledAvg_eq A θ hj _ _ hr,
      P.scaledAvg_eq A θ hj _ _ hr, P.avg_add hν ha θ hr, mul_add]
  simp [scaledAvg, scaled, hr]

theorem scaledAvg_smul (A : Space d × Space d → ℝ) (θ : Shape) (m : ℕ)
    (x : Space d) (c : ℝ) (u : Lp ℝ 2 ν) (r : ℝ) :
    P.scaledAvg m A θ (c • u) x r = c * P.scaledAvg m A θ u x r := by
  rw [scaledAvg, scaledAvg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c u] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]

def integralEval (hν : ν P.K ≠ ⊤) (ha : ContDiffOn ℝ ∞ A R.D)
    (hg : ContDiffOn ℝ ∞ G V) (hp : ∀ z ∈ V, ∀ u, u ≠ 0 → 0 < ⟪G z u,u⟫)
    (θ : Shape) {j : ℕ} (hj : k+d < j) : Evaluation ν k := by
  refine Evaluation.entry (fun p : Lp ℝ 2 ν × Space d =>
    ∫ r in (0 : ℝ)..P.radius, P.scaledAvg (j-d) A θ p.1 p.2 r)
    (P.smooth_integral hν ha hg hp θ (by omega)) ?_ ?_
  · intro x u v
    have hc := P.continuous_scaledAvg hν ha hg hp θ (m := j-d) (by omega)
    rw [← intervalIntegral.integral_add ((hc u x).intervalIntegrable _ _)
      ((hc v x).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun r _ => P.scaledAvg_add hν ha θ (by omega : d ≤ j)
      x u v r
  · intro x c u
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => P.scaledAvg_smul A θ _ x c u r

end Kirchhoff.Weights.Domains.Chart.Patch
