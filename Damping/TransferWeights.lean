module

public import Damping.TransferWindow
public import Damping.ArcsDelta

@[expose] public section

/-!
# The actual difference weight

It is one on the active set and λ_l on a passive label of generation l.
The active damping bound uses H2 at the current clock.
-/

noncomputable section
namespace Damping.Transfer.Modal

open Damping.Arcs Damping.Waits
open Finset

variable {ι : Type*} [DecidableEq ι]
variable {a R β B L C : ℝ} {U S H : ℕ → ℝ} {l : ι → ℕ} {ω : ι → ℝ}
variable {γ : ℝ → ℝ} {I A : Finset ι} {j : ℕ}

theorem Box.difference (h : Box a R β B L C U S H l ω γ I A j) :
    Scale I C (err U R a j) (weight a R l A) (relative a R j ω)
      (decay a R β j ω γ) (cost a R l A) :=
  ⟨fun i _ => h.cost_one i, fun i _ => h.cost_sq i, fun _ => h.rel_cost, fun _ => h.drag_cost⟩

theorem cost_active {i : ι} (hi : i ∈ A) (a R : ℝ) (l : ι → ℕ) :
    cost a R l A i = 1 := ite_eq_left hi

theorem cost_inactive {i : ι} (hi : i ∉ A) (a R : ℝ) (l : ι → ℕ) :
    cost a R l A i = freq R a (l i) := ite_eq_right hi

end Damping.Transfer.Modal
