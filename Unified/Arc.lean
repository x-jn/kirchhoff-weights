module

public import Unified.ArcUndamped
public import Unified.ArcParameter
public import Unified.ArcReference
public import Unified.ArcSupport
public import Unified.ArcUnion
public import Damping.ArcsSegmentForward

@[expose] public section

/-!
# Finite arcs for the unified threshold construction

The theorem arcs chooses a common window, parameter ball and
comparison bounds, then a threshold on R for the fixed family of
schedules. Ready.solve produces the actual solution and comparison
solutions at any node, and Ready.undamped gives its specialization.

* Step.single covers the differential and transfer bounds and the loss.
* Step.output, Step.external, Solution.column and Box.passive give the
  moving-parameter comparisons. Solution.column also works outside
  the finite support.
* Uniform.slots and Step.columns give the derivative and measurement
  statements in the stored coordinates.
* Ready.compare below gives the simultaneous two-state estimates
  in the physical section distance, with arbitrary finite supports.

The continued undamped family and physical frequency data are inputs.
This module concerns finite arcs only.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Damping.Waits
open Damping.Transfer.Modal (relative decay weight)

variable {ι : Type*} [DecidableEq ι] {A B B' : Finset ι}
  {a R β E E' E'' H T m V t₀ t₁ K Λ L d₀ u C ϵ δ σ κ t s S' t' s' S'' : ℝ}
  {U S W : ℕ → ℝ} {gen : ι → ℕ} {ω η : ι → ℝ} {γ : ℝ → ℝ} {j : ℕ}
  {P Q P' Q' x v y w Y V' x' v' y' w' Y' V'' : ι → ℝ → ℝ}
  {i l : A} {z z' : Modal.Mark.Chart ↥A} {J : ℝ × ℝ → Modal.Mark.Chart ↥A}
  {D : ℝ × ℝ → ℝ} {F G : ℝ × ℝ → ι → ℝ → ℝ}

theorem Ready.compare (h : Ready a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ U S W)
    (p : Data B A a R β E E' H Λ L δ U S W gen ω η γ j P Q i z (J (β,E)))
    (p' : Data B' A a R β E E'' H Λ L δ U S W gen ω η γ j P' Q' i z' (J (β,E)))
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G)
    (q : Step B A β E E' H T (err U R a j) σ (D (β,E)) u κ (V/3) C
      (weight a R gen A) (relative a R j ω) (decay a R β j ω γ) η
      P Q x v y w Y V' i l z t s S')
    (q' : Step B' A β E E'' H T (err U R a j) σ (D (β,E)) u κ (V/3) C
      (weight a R gen A) (relative a R j ω) (decay a R β j ω γ) η
      P' Q' x' v' y' w' Y' V'' i l z' t' s' S'')
    {d : ℝ} (hd : 0 ≤ d) (hz : ∀ n, n ≠ i → ‖z n - z' n‖ ≤ d) :
    Twin ((B ∪ B') ∪ A) (B ∪ B') A β T (err U R a j) C
      (d + |E'-E''| +
        ∑ n ∈ B ∪ B', Damping.Waits.freq R a (gen n) *
          (‖(x n 0,v n 0)‖ + ‖(x' n 0,v' n 0)‖) * ‖(x n 0,v n 0) - (x' n 0,v' n 0)‖)
      (relative a R j ω) (decay a R β j ω γ) x v x' v' t t' := by
  have h₁ := h.input p o
  have h₂ := h.input p' o
  have hh := h.box.choose.reserve.here.compare_steps h₁ h₂ q q' hd hz
  rw [physical_distance (h₁.band.union h₂.band).disjoint] at hh
  exact hh

end Kirchhoff.Unified.Arc
