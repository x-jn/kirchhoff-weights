module

public import Kirchhoff.Gevrey.FixedResidualPattern
public import Kirchhoff.Gevrey.Orbit

@[expose] public section

/-!
# From the fixed-energy variational equation to active orbits

The active equations hold even if no passive equation has yet been
proved. The exterior coordinates are taken in the receiving chart.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Pattern

open Cascade Cascade.Trial Cascade.Trial.ArcTable Cascade.EdgeTypes Filter
open Cascade.Gluing (Pair Correction)
open FixedResidual (ArcEstimates Flights)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} (p : Pattern B K)
  {he : Frequencies.Admissible R p.freq} {time : Active.Stops N w}
  {x y : Table N w Pair}

/-- A single choice of crossing times for all the trial short arcs suffices. -/
theorem eventually_residual_of_short {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ J : ℕ in atTop, ∀ {R N : ℕ} {w : ℕ → ℕ}
      {he : Frequencies.Admissible R p.freq} {time : Active.Stops N w},
      (∀ x ∈ (p.data J R N w).box, p.Short J he x (time x)) →
      ∀ x ∈ (p.data J R N w).box, Wiring.ResidualBound I B.α 0 0
        (p.residual J R (p.ω he) (σ B R) time x) (ρ * Scale.eps J) := by
  filter_upwards [p.eventually_residual hρ] with J hJ
  intro R N w he time hshort
  exact hJ (nominal := p.nominal) (fun _ _ _ _ => rfl)
    (fun x hx s => ((hshort x hx).bounds s).estimates) (fun x hx => (hshort x hx).flight)

variable {u : Wiring.Table w (kind (N := N) p.p p.tag) EdgeTypes.S}

/-- Local linear and nonlinear equations on each step before Brouwer. -/
theorem stepControl_of_residual (hs : p.Short J he x (time x))
    (hr : Wiring.Recurrence p.jac (p.residual J R (p.ω he) (σ B R) time x) u)
    (s t : Node N w) (h : Step s t) :
    FixedStepControl B.β B.E (B.d/2) B.D (p.ω he) (σ B R) x
      (Active.corrected I (kind_card p.p p.tag) (p.data J R N w) u) s t (time x s) :=
  (hs.flight s t h).stepControl B.hd (p.residual_correction hr h)

/-- No information about passive propagation is needed at this point. -/
theorem activeExact_of_residual
    (hr : Wiring.Recurrence p.jac (p.residual J R (p.ω he) (σ B R) time x) u)
    (hfix : ∀ s : Node N w, ∀ i : Mode N, i.val ∈ activeAt (edge s) →
      x s i = Active.corrected I (kind_card p.p p.tag) (p.data J R N w) u s i) :
    p.ActiveExact he x (time x) :=
  fun _ _ h => FixedResidual.active_exact (p.residual_along J R N w) hr hfix h

/-- This version also applies after the correction variables have been
eliminated from the fixed-point problem. -/
theorem activeExact_of_stepControl {τ : Node N w → ℝ}
    (hs : ∀ s t, Step s t →
      FixedStepControl B.β B.E (B.d/2) B.D (p.ω he) (σ B R) x y s t (τ s))
    (hfix : ∀ s : Node N w, ∀ i : Mode N, i.val ∈ activeAt (edge s) → x s i = y s i) :
    p.ActiveExact he x τ := by
  intro s t h i hi hne
  obtain ⟨C, hC, hstep, hfixed⟩ := (hs s t h).correction
  apply Correction.fixed_slot hstep _ ((hC i).mpr hi) hne
  have hr (s₀ : Node N w) (hs : edge s₀ = edge s) :
      Gluing.restrict C.active (markMode s₀) (x s₀) =
        Gluing.restrict C.active (markMode s₀) (y s₀) := by
    funext j
    unfold Gluing.restrict
    split
    · rename_i hj
      exact hfix s₀ j (hs.symm ▸ (hC j).mp hj.1)
    · rfl
  unfold Correction.Fixed
  rw [hr s rfl, hr t h.1.symm]
  exact hfixed

#print axioms eventually_residual_of_short
#print axioms stepControl_of_residual
#print axioms activeExact_of_residual
#print axioms activeExact_of_stepControl

end Kirchhoff.Gevrey.Pattern
