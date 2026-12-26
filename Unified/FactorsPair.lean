module

public import Unified.FactorsIncoming
public import Unified.FactorsCell
public import Weights.PhaseCell

@[expose] public section

/-!
# Incoming cell bounds on the same continued cut

The terminal phase uses the target frame and the active coordinates
at positive native indices. The flight is shared with the source half.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Modal Modal.Mark Directions Weights.Coupled Weights.Inverse Weights.Phase
open BoundedContinuousFunction Metric

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Cut.Base ι} {x : Cut.Base ι → ℤ →ᵇ Coords r} {l u : Cut.Base ι → Coords r}
    {μ M d ρ ν A K : ℝ} {D : HalfStay.Data}

theorem in_entries (hc : b.Continued ν A K p (x p) (l p) (u p))
    (ht : TailControl x l u p d μ M)
    (hd : 0 < d) (hμ : 0 < μ) (hM : 0 < M)
    (hU : (inCell b x u p.2 ρ).period p.1 = D.U)
    (hA : ∀ n, (inCell b x u p.2 ρ).arc n p.1 = D.A n)
    (hF : (inCell b x u p.2 ρ).flight p.1 = D.flight) (hout : ¬D.out) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ (h : ι → ℝ) (ρ' ζ : ℝ), ζ ≤ R → ‖h-p.2‖ ≤ ζ → |ρ'-ρ| ≤ ζ →
        (∀ q, ‖q-p.1‖ ≤ R → ((inCell b x u h ρ').period q).det = 1 ∧
          ‖(inCell b x u h ρ').period q - D.U‖ ≤ C * (‖q-p.1‖ + ζ)) ∧
        CellBounds (inCell b x u h ρ') D p.1 R C (Real.exp (-μ)) ζ := by
  obtain ⟨R,C,hR,hC,hv⟩ := tail_steps hc ρ ht hd hμ hM
  refine ⟨R,C,hR,hC,?_⟩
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
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q hq
    refine ⟨cutTransfer_det ..,?_⟩
    rw [← hU]
    exact (hv.last _ (hw q hq) _ (mem_closedBall_self hR.le)).trans
      (mul_le_mul_of_nonneg_left (hz q) hC.le)
  · intro q hq n
    rw [Weights.Phase.orient,ite_eq_right hout,← hA]
    have hn := step ((n:ℤ)+1) q hq
    rw [matrixStep,Cut.tag_right (show 0 < (n:ℤ)+1 by omega)] at hn
    exact hn
  · intro _ q hq
    rw [← hF]
    exact step 0 q hq
  · intro q hq t ht
    have he : ‖w q - w t‖ = ‖q-t‖ := by
      rw [← dist_eq_norm]
      simp [w,dist_eq_norm]
    exact (hv.last _ (hw q hq) _ (hw t ht)).trans_eq (congrArg (C * ·) he)
  · intro q hq n
    have hn := hv.future _ (hw q hq) n
    rw [matrixStep,Cut.tag_right (show 0 < (n:ℤ)+1 by omega)] at hn
    exact hn

theorem in_controlled (hc : b.Continued ν A K p (x p) (l p) (u p))
    (ht : TailControl x l u p d μ M)
    (hd : 0 < d) (hμ : 0 < μ) (hM : 0 < M)
    (hU : (inCell b x u p.2 ρ).period p.1 = D.U)
    (hA : ∀ n, (inCell b x u p.2 ρ).arc n p.1 = D.A n)
    (hF : (inCell b x u p.2 ρ).flight p.1 = D.flight) (hout : ¬D.out) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ (h : ι → ℝ) (ρ' ζ : ℝ), ζ ≤ R → ‖h-p.2‖ ≤ ζ → |ρ'-ρ| ≤ ζ →
        CellBounds (inCell b x u h ρ') D p.1 R C (Real.exp (-μ)) ζ := by
  obtain ⟨R,C,hR,hC,h⟩ := in_entries hc ht hd hμ hM hU hA hF hout
  exact ⟨R,C,hR,hC,fun η r ζ hz hh hr => (h η r ζ hz hh hr).2⟩

end Kirchhoff.Unified.Select
