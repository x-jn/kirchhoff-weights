module

public import Kirchhoff.Cascade.TrialForcing

@[expose] public section

/-!
# Extending the active solve from the compact box

The finite linear system is solved only on the admissible trial tables.
Extending the result by zero gives a total function for the Brouwer update.
Continuity is needed only on the box itself.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.Active

open Gluing
open scoped Classical

variable {N : ℕ} {w : ℕ → ℕ} {K : Type*}
  {kind : Wiring.Edge N → K} {S : K → Type*}
  {D : Data N w Pair}

def lift (f : D.box → Wiring.Table w kind S) (x : Table N w Pair) : Wiring.Table w kind S :=
  if hx : x ∈ D.box then f ⟨x, hx⟩ else 0

@[simp] theorem lift_apply (f : D.box → Wiring.Table w kind S) {x : Table N w Pair}
    (hx : x ∈ D.box) : lift f x = f ⟨x, hx⟩ := by
  rw [lift, dite_eq_left hx]

theorem lift_continuousOn {f : D.box → Wiring.Table w kind S}
    (hf : Continuous f) : ContinuousOn (lift f) D.box := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine hf.congr ?_
  intro x
  exact (lift_apply f x.property).symm

theorem corrected_lift_continuousOn [∀ k, Fintype (S k)] (I : ∀ k, S k)
    (hc : ∀ e, Fintype.card (S (kind e)) = slotCount e.val)
    {f : D.box → Wiring.Table w kind S} (hf : Continuous f) :
    ContinuousOn (fun x => corrected I hc D (lift f x)) D.box :=
  (corrected_continuous I hc D).comp_continuousOn' (lift_continuousOn hf)

end Kirchhoff.Cascade.Trial.Active
