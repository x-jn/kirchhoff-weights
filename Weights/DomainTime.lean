module

public import Weights.DomainFormula
public import Weights.KernelSmoothTime
import Mathlib.Tactic.Linarith

/-!
# Commutation with time differentiation for Euclidean representatives

The evaluation at one interior point uses a finite sum of continuous
linear functionals on graph powers. This proves the time equation even
for one-sided derivatives at an endpoint.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {d n : ℕ} {Ω : Set (Space d)} {b : Boundary} {R : ℝ} {x : Space d}

private theorem weighted_linear (θ : Profile) (hn : d < 2*n+1)
    (hR : 0 < R) (hB : closedBall x R ⊆ Ω) {r : ℝ} (hr : r ∈ uIcc 0 R) :
    ∃ L : H Ω →L[ℝ] ℝ, ∀ u : H Ω, weightedAverage θ n u x r = L u := by
  rw [uIcc_of_le hR.le] at hr
  rcases hr.1.eq_or_lt with h | h
  · subst r
    exact ⟨0, fun u => by simp [weightedAverage, weightedKernel, cone]⟩
  let φ := test θ h ((closedBall_subset_closedBall hr.2).trans hB)
  refine ⟨r ^ (2*n+1) • innerSL ℝ φ.val, fun u => ?_⟩
  rw [weightedAverage_eq θ hn.le u x h]
  change r ^ (2*n+1) * (∫ y, φ.f y * u y ∂μ Ω) = r ^ (2*n+1) * ⟪φ.val,u⟫
  rw [← φ.inner_val, real_inner_comm]

def remainderLinear (θ : Profile) (hn : d < 2*n+1) (hR : 0 < R)
    (hB : closedBall x R ⊆ Ω) : H Ω →L[ℝ] ℝ where
  toFun u := ∫ r in (0 : ℝ)..R, weightedAverage θ n u x r
  map_add' u v := by
    rw [← intervalIntegral.integral_add
      ((continuous_weightedAverage θ hn u x).intervalIntegrable _ _)
      ((continuous_weightedAverage θ hn v x).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro r hr
    obtain ⟨L,hL⟩ := weighted_linear θ hn hR hB hr
    exact (hL (u+v)).trans ((map_add L u v).trans (congrArg₂ (· + ·) (hL u).symm (hL v).symm))
  map_smul' c u := by
    change (∫ r in (0 : ℝ)..R, weightedAverage θ n (c • u) x r) =
      c * (∫ r in (0 : ℝ)..R, weightedAverage θ n u x r)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    obtain ⟨L,hL⟩ := weighted_linear θ hn hR hB hr
    exact (hL (c • u)).trans ((map_smul L c u).trans (congrArg (c • ·) (hL u).symm))
  cont := (contDiff_remainder (Ω := Ω) θ (k := 0) (n := n) (by omega) R).continuous.comp
    (f := fun u => (u,x)) (continuous_id.prodMk continuous_const)

variable {J : Set ℝ} {t : ℝ} {u : ℕ → ℝ → H Ω} {v : ℕ → H Ω}

theorem hasDerivWithinAt_jet_time (n : ℕ) (hR : 0 < R) (x : Space d)
    (hu : ∀ j, HasDerivWithinAt (u j) (v j) J t) :
    HasDerivWithinAt (fun s => jet (fun j => u j s) n x R) (jet v n x R) J t := by
  induction n with
  | zero =>
    simp only [jet, telescope_zero]
    exact hasDerivWithinAt_average_time (profile 0) hR x (hu 0)
  | succ n ih =>
    simp only [jet, telescope_succ]
    exact ih.add ((hasDerivWithinAt_average_time (profile (n+1)) hR x (hu (n+1))).const_mul _)

theorem hasDerivWithinAt_formula (hn : d < 2*n+1) (hR : 0 < R)
    (hB : closedBall x R ⊆ Ω)
    (hu : ∀ j, HasDerivWithinAt (u j) (v j) J t) :
    HasDerivWithinAt (fun s => formula n R (fun j => u j s) x) (formula n R v x) J t := by
  let L := remainderLinear (profile (n+1)) hn hR hB
  have hr : HasDerivWithinAt (fun s => L (u (n+1) s)) (L (v (n+1))) J t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hu (n+1))
  exact ((hasDerivWithinAt_jet_time n hR x hu).add
    (hr.const_mul (coefficient n / 2))).div_const (mass d base)

theorem hasDerivWithinAt_representative (ho : IsOpen Ω) (hx : x ∈ Ω) (ht : t ∈ J)
    (hu : ∀ j, HasDerivWithinAt (u j) (v j) J t)
    (hg : ∀ j, ∀ s ∈ J, (u j s, u (j+1) s) ∈ (laplacian Ω b).graph)
    (hv : ∀ j, (v j, v (j+1)) ∈ (laplacian Ω b).graph) :
    HasDerivWithinAt (fun s => representative (u 0 s) x) (representative (v 0) x) J t := by
  obtain ⟨ε,hε,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let R := ε / 2
  have hR : 0 < R := half_pos hε
  have hB' : closedBall x (2*R) ⊆ Ω := by rw [show 2*R = ε by unfold R; ring]; exact hB
  have hn : d < 2*d+1 := by omega
  have he (s : ℝ) (hs : s ∈ J) : representative (u 0 s) x =
      formula d R (fun j => u j s) x :=
    representative_eq_formula ho (u := fun j => u j s)
      (fun j => hg j s hs) hn hR hB'
  rw [representative_eq_formula ho hv hn hR hB']
  refine (hasDerivWithinAt_formula hn hR
    ((closedBall_subset_closedBall (show R ≤ 2*R by linarith)).trans hB') hu).congr ?_ (he t ht)
  exact he

end Kirchhoff.Weights.Domains.Radial
