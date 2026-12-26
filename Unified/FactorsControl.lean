module

public import Unified.FactorsMatrices
public import Weights.FactorsVariation

@[expose] public section

/-!
# Physical parameters and frequency displacement in the same ball

The natural parameter norm is the maximum over the two physical
entries, the active vector and the rate of the spectator. Restricting
this ball to the varying physical coordinates gives exactly the
radius and constants in the integer selection argument.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Modal Modal.Mark Directions Weights.Coupled BoundedContinuousFunction Metric

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Cut.Base ι} {x : Cut.Base ι → ℤ →ᵇ Coords r} {l u : Cut.Base ι → Coords r}
    {ρ R C τ : ℝ} {D : HalfStay.Data}

theorem control_of_bounds (hv : StepBounds b x l u p ρ R C τ)
    (hR : 0 < R) (hC : 0 < C)
    (hU : (outCell b x l p.2 ρ).period p.1 = D.U)
    (hA : ∀ n, (outCell b x l p.2 ρ).arc n p.1 = adjugate (D.A n))
    (hF : (outCell b x l p.2 ρ).flight p.1 = D.flight) :
    ∀ (h : ι → ℝ) (ρ' ζ : ℝ), ζ ≤ R → ‖h-p.2‖ ≤ ζ → |ρ'-ρ| ≤ ζ →
      Controlled (outCell b x l h ρ') D p.1 R C τ ζ := by
  intro h ρ' ζ hζ hh hρ
  let w := fun q : Forecast.Parameter => ((q,h),ρ')
  have hw (q) (hq : ‖q-p.1‖ ≤ R) : w q ∈ closedBall (p,ρ) R := by
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le (max_le hq (hh.trans hζ)) (hρ.trans hζ)
  have hz (q) : ‖w q - (p,ρ)‖ ≤ ‖q-p.1‖ + ζ := by
    have h1 : ‖q-p.1‖ ≤ ‖q-p.1‖ + ζ := le_add_of_nonneg_right ((abs_nonneg _).trans hρ)
    have h2 : ζ ≤ ‖q-p.1‖ + ζ := le_add_of_nonneg_left (norm_nonneg _)
    rw [← dist_eq_norm,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le (max_le h1 (hh.trans h2)) (hρ.trans h2)
  have step (n : ℤ) (q) (hq : ‖q-p.1‖ ≤ R) :
      ‖matrixStep b x n (w q) - matrixStep b x n (p,ρ)‖ ≤ C * (‖q-p.1‖+ζ) :=
    (hv.steps n _ (hw q hq) _ (mem_closedBall_self hR.le)).trans
      (mul_le_mul_of_nonneg_left (hz q) hC.le)
  constructor
  · intro q hq
    refine ⟨cutTransfer_det ..,?_⟩
    rw [← hU]
    exact (hv.first _ (hw q hq) _ (mem_closedBall_self hR.le)).trans
      (mul_le_mul_of_nonneg_left (hz q) hC.le)
  · intro q hq n
    refine ⟨cutTransfer_det ..,?_⟩
    rw [← hA]
    have hn := step (-((n+1 : ℕ):ℤ)) q hq
    rw [matrixStep,Cut.tag_left (show -((n+1 : ℕ):ℤ) < 0 by omega)] at hn
    exact hn
  · intro q hq
    rw [← hF]
    exact step 0 q hq
  · intro q hq t ht
    have he : ‖w q - w t‖ = ‖q-t‖ := by
      rw [← dist_eq_norm]
      simp [w,dist_eq_norm]
    exact (hv.first _ (hw q hq) _ (hw t ht)).trans_eq (congrArg (C * ·) he)
  · intro q hq n
    have hn := hv.past _ (hw q hq) n
    rw [matrixStep,Cut.tag_left (show -((n+1 : ℕ):ℤ) < 0 by omega)] at hn
    exact hn

end Kirchhoff.Unified.Select
