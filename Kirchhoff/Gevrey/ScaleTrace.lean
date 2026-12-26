module

public import Kirchhoff.Gevrey.FixedArcs
public import Kirchhoff.Gevrey.ScaleExtract

@[expose] public section

/-!
# Terminal transport through a sequence of matched finite systems

The estimate on the right of the frequency band retains the actual
matched arcs, including the last state of each finite approximation.
The lower bound concerns a finite packet at a time. It therefore passes
to the left trace by coordinatewise convergence.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Scale

open Cascade Trial Trial.ArcTable
open FixedTerminal (Approximation)
open Duration (start)
open Terminal (packet)
open Filter

variable {β E : ℝ} {N : ℕ} {w : ℕ → ℕ}

def TraceFar (A : ArcTable N w) (e : Label ↪ ℕ) (r a β E : ℝ)
    (H : ℕ → ℝ) (K : ℕ) (ξ : ℝ) : Prop :=
  let P := A.fixedPlan e r a
  ∀ j : ℕ, j+K+2 < N → ∀ i : Mode N, (i.val.1 = j ∨ i.val.1 = j+1) →
    ‖Gluing.slot (P.state β E (Trial.offset w (4*(j+K+2)))) i‖ ≤
      Real.exp (ξ * H i.val.1) * ‖Gluing.slot (P.state β E (Trial.offset w (4*N))) i‖

def TraceFamily (e : Label ↪ ℕ) (r a η : ℝ) (H : ℕ → ℝ) (C : ℕ) (l u β E : ℝ)
    (K : ℕ) (ξ : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ w : ℕ → ℕ, FixedWindow H C N w ∧
    ∃ A : ArcTable N w, A.FixedFits e r a η H l u β E ∧ TraceFar A e r a β E H K ξ

def FiniteFar (P : Approximation β E) (H : ℕ → ℝ) (K : ℕ) (ξ : ℝ) : Prop :=
  ∀ N j : ℕ, j+K+2 < N → ∀ n ∈ packet P.slot j, ∃ l : ℕ, (l = j ∨ l = j+1) ∧
    ‖(P.X N (start (P.d N) (j+K+2)) n, P.V N (start (P.d N) (j+K+2)) n)‖ ≤
      Real.exp (ξ * H l) * ‖(P.X N (start (P.d N) N) n, P.V N (start (P.d N) N) n)‖

def FiniteLower (P : Approximation β E) (H : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ᶠ N : ℕ in atTop,
    E/2 ≤ Real.exp (C * H j) *
      (∑ n ∈ packet P.slot j, (P.X N (start (P.d N) N) n ^ 2 + P.V N (start (P.d N) N) n ^ 2))

def TraceLower {P : Approximation β E} (w : P.Trajectory) (H : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j, E/2 ≤ Real.exp (C * H j) *
    (∑ n ∈ packet P.slot j, (w.p n ^ 2 + w.q n ^ 2))

end Kirchhoff.Gevrey.Scale
