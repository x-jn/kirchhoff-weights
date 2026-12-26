module

public import Weights.FactorsVariation
public import Weights.InverseTail

@[expose] public section

/-!
# Lipschitz transfer bounds for the full parameter continuation

A tail estimate at just one index on each side bounds the changes
of both fixed points. No derivative of the inverse of a perturbed
period is needed.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Modal Modal.Mark Inverse Metric BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι}
    {b : Cut r k} {p : Cut.Base ι} {ρ d A C μ K M ν : ℝ}
    {x : Cut.Base ι → ℤ →ᵇ Coords r} {l u : Cut.Base ι → Coords r}

theorem tail_marks (ht : TailControl x l u p d μ M)
    (hμ : 0 < μ) (hM : 0 < M) (n : ℤ) :
    OnBall (markAt l u n) p d (1 + 2*M) := by
  intro q hq t hq'
  have h1 : ‖x q n - x t n‖ ≤ M * ‖q-t‖ :=
    (norm_coe_le_norm (x q - x t) n).trans (ht.ordinary q hq t hq')
  have h2 : ‖tailAt x l u n q - tailAt x l u n t‖ ≤ M * ‖q-t‖ := by
    refine (ht.change n q hq t hq').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_of_le_one_right hM.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le)
        (UniformInverse.Profile.distance_nonneg n)))
  have he : markAt l u n q - markAt l u n t =
      (x q n - x t n) - (tailAt x l u n q - tailAt x l u n t) := by
    unfold tailAt
    abel
  rw [he]
  exact (norm_sub_le ..).trans ((add_le_add h1 h2).trans (by linarith [norm_nonneg (q-t)]))

theorem tail_steps (hc : b.Continued ν C K p (x p) (l p) (u p)) (ρ : ℝ)
    (ht : TailControl x l u p d μ M)
    (hd : 0 < d) (hμ : 0 < μ) (hM : 0 < M) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ StepBounds b x l u p ρ R B (Real.exp (-μ)) := by
  have hA : 1 ≤ 1 + 2*M := by linarith
  have hM' : M ≤ 1 + 2*M := by linarith
  refine varied_steps hc ρ hd hA hμ ?_ (tail_marks ht hμ hM 0) (tail_marks ht hμ hM 1) ?_
  · intro q hq t ht'
    exact (ht.ordinary q hq t ht').trans (mul_le_mul_of_nonneg_right hM' (norm_nonneg _))
  · intro q hq
    exact geometric_weaken (ht.size q hq) hM.le hM' le_rfl

end Kirchhoff.Weights.Coupled
