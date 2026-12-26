module

public import Unified.FactorsControl
public import Weights.FactorsTail

@[expose] public section

/-!
# Outgoing integer-selection estimates at one physical anchor

The connected witness is at the nominal parameter only. Every
matrix of the perturbed cell is read from the common continued path.
All parameter and frequency radii are fixed before the trial count.
-/

noncomputable section
namespace Kirchhoff.Unified.Select

open Cascade Modal Modal.Mark Directions Weights.Coupled Weights.Inverse BoundedContinuousFunction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ι} {b : Cut r k}
    {p : Cut.Base ι} {x : Cut.Base ι → ℤ →ᵇ Coords r} {l u : Cut.Base ι → Coords r}
    {μ M d ρ ν A K : ℝ} {D : HalfStay.Data}

theorem out_controlled (hc : b.Continued ν A K p (x p) (l p) (u p))
    (ht : TailControl x l u p d μ M)
    (hd : 0 < d) (hμ : 0 < μ) (hM : 0 < M)
    (hU : (outCell b x l p.2 ρ).period p.1 = D.U)
    (hA : ∀ n, (outCell b x l p.2 ρ).arc n p.1 = adjugate (D.A n))
    (hF : (outCell b x l p.2 ρ).flight p.1 = D.flight) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ (h : ι → ℝ) (ρ' ζ : ℝ), ζ ≤ R → ‖h-p.2‖ ≤ ζ → |ρ'-ρ| ≤ ζ →
        Controlled (outCell b x l h ρ') D p.1 R C (Real.exp (-μ)) ζ := by
  obtain ⟨R,C,hR,hC,hv⟩ := tail_steps hc ρ ht hd hμ hM
  exact ⟨R,C,hR,hC,control_of_bounds hv hR hC hU hA hF⟩

end Kirchhoff.Unified.Select
