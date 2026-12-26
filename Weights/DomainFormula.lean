module

public import Weights.DomainRepresentative
public import Weights.DomainAverage
public import Weights.DomainRemainder
import Mathlib.Tactic.Linarith

/-!
# A local integral formula for the smooth interior representative
-/

@[expose] public section

noncomputable section

namespace Kirchhoff.Weights.Domains.Radial

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENat

variable {d n k : ℕ} {Ω : Set (Space d)} {b : Boundary} {R : ℝ}

def formula (n : ℕ) (R : ℝ) (u : ℕ → H Ω) (x : Space d) : ℝ :=
  (jet u n x R + (coefficient n / 2) *
    (∫ s in (0 : ℝ)..R, weightedAverage (profile (n+1)) n (u (n+1)) x s)) / mass d base

theorem ae_formula (ho : IsOpen Ω) {u : ℕ → H Ω}
    (hu : ∀ j, (u j, u (j+1)) ∈ (laplacian Ω b).graph)
    (hn : d < 2*n+1) (hR : 0 < R) :
    ∀ᵐ x ∂μ Ω, closedBall x R ⊆ Ω → formula n R u x = u 0 x := by
  filter_upwards [ae_tendsto_jet ho u] with x hx hB
  let err := weightedAverage (profile (n+1)) n (u (n+1)) x
  have hc : Continuous err := continuous_weightedAverage _ hn _ _
  have hd (s : ℝ) (hs : s ∈ Ioo 0 R) :
      HasDerivAt (jet u n x) (-(coefficient n / 2) * err s) s := by
    unfold err
    rw [weightedAverage_eq _ hn.le _ _ hs.1, ← mul_assoc]
    exact hasDerivAt_jet ho hu n hs.1 ((closedBall_subset_closedBall hs.2.le).trans hB)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hd
    ((continuous_const.mul hc).intervalIntegrable _ _) (hx n)
    ((hasDerivAt_jet ho hu n hR hB).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_const_mul] at hi
  unfold formula
  rw [div_eq_iff (base_mass_pos d).ne']
  unfold err at hi
  linarith

theorem contDiffOn_formula {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {u : ℕ → P → H Ω} {x : P → Space d}
    (hu : ∀ j, ContDiffOn ℝ k (u j) S) (hx : ContDiffOn ℝ k x S)
    (hn : k+d < 2*n+1) (hR : 0 < R) :
    ContDiffOn ℝ k (fun p => formula n R (fun j => u j p) (x p)) S := by
  have ht (j : ℕ) : ContDiffOn ℝ k
      (fun p => average (profile j) R (x p) (u j p)) S :=
    ((contDiff_average (Ω := Ω) (profile j) hR).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).fun_comp_contDiffOn
      (f := fun p => (u j p, x p)) ((hu j).prodMk hx)
  have hj : ContDiffOn ℝ k (fun p => jet (fun j => u j p) n (x p) R) S :=
    ContDiffOn.sum (s := Finset.range (n+1))
      (f := fun j p => coefficient j * R ^ (2*j) * average (profile j) R (x p) (u j p))
      (fun j _ => contDiffOn_const.mul (ht j))
  have hr := (contDiff_remainder (Ω := Ω) (profile (n+1)) hn R).fun_comp_contDiffOn
    (f := fun p => (u (n+1) p, x p)) ((hu (n+1)).prodMk hx)
  exact (hj.add (contDiffOn_const.mul hr)).div_const _

theorem continuous_formula (hn : d < 2*n+1) (hR : 0 < R) (u : ℕ → H Ω) :
    Continuous (formula n R u) := by
  have h := contDiffOn_formula (S := univ) (k := 0) (n := n) (x := id)
    (u := fun j (_ : Space d) => u j) (fun _ => contDiffOn_const) contDiffOn_id
    (by omega) hR
  exact continuousOn_univ.mp h.continuousOn

theorem representative_eq_formula (ho : IsOpen Ω) {u : ℕ → H Ω}
    (hu : ∀ j, (u j, u (j+1)) ∈ (laplacian Ω b).graph)
    (hn : d < 2*n+1) (hR : 0 < R) {x : Space d} (hB : closedBall x (2*R) ⊆ Ω) :
    representative (u 0) x = formula n R u x := by
  have hx := hB (mem_closedBall_self (by positivity))
  refine representative_eq_of_local ho _ hx (ball_mem_nhds x hR)
    (continuous_formula hn hR u).continuousAt ?_
  filter_upwards [ae_formula ho hu hn hR] with y hy h
  exact hy ((closedBall_subset_closedBall' (by linarith only [mem_ball.mp h] :
    R + dist y x ≤ 2*R)).trans hB)

end Kirchhoff.Weights.Domains.Radial
