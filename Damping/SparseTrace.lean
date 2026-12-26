module

public import Damping.SparseTransmission
public import Damping.TransferTrial

@[expose] public section

/-!
# The observed transfer of the actual nonlinear trial

The active set uses the edge owning the current return, including the
part after the central flight. At every step the equality of the two
transfer definitions follows from uniqueness on the stopped interval.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Directions
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Trace Trial Guide)
open Real

variable {σ : Type} {p M K W : ℕ} {cl : Clock σ p M}
    {a R β : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ} {sign : ℕ → ℝ} {y : Run}

def runTrace (cl : Clock σ p M) (β : ℝ) (ω : Label → ℝ) (γ : ℝ → ℝ) (y : Run) :
    Trace Label where
  modes := support M
  active j := activeAt (cl.owner j)
  generation := Prod.fst
  frequency := ω
  friction := γ
  base := β
  duration := y.D
  x := y.x
  v := y.v

theorem runTrace_active {j : ℕ} (hj : j < cl.N) :
    (runTrace cl β ω γ y).active j ⊆ (runTrace cl β ω γ y).modes :=
  active_subset (cl.strict.lt_iff_lt.mp ((cl.owner_mem j).1.trans_lt hj))

variable [NeZero p] {x : cl.Path}

theorem reduced_eq_trace
    (h : cl.Launched a R β ω (fun i => Real.sqrt β * γ (ω i)) sign x y)
    (ht : cl.Stopped a R ω sign y) :
    cl.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) y =
      fun i => (runTrace cl β ω γ y).plane a R (ω i) cl.short cl.long cl.out cl.N := by
  funext i j
  by_cases hj : j < cl.N
  · rw [reduced_at_stop h ht i hj,Trace.plane,Transfer.plane_eq _ hj]
    rfl
  · simp only [Clock.reduced,ite_eq_right hj,Trace.plane,Transfer.plane]

end Damping.Sparse
