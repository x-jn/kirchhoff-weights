module

public import Kirchhoff.Gevrey.Problem

@[expose] public section
/-!
# A capped solution at each cutoff and every choice of waiting integers

The same projection margin is used for constructing the solution and for
comparing two different solutions. Neither the band noncancellation test
nor any phase continuity in the chosen integers enters this proof.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Pattern
open Cascade Trial Trial.ArcTable MarkedFrames EdgeTypes Filter
open Gluing (Pair)
open ActiveInverse (Solvable PhysicalEstimate)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {η χ b ρ : ℝ}
    (p : Pattern B K) (he : Frequencies.Admissible R p.freq)

set_option maxHeartbeats 900000 in
theorem solve (hη : 0 < η) (hb : 0 < b)
    (hD : (p.data J R N w).EndpointBounds) (hs : Solvable p J R N w η ρ)
    {time : Active.Stops N w} (ht : ∀ s t, Step s t →
      ContinuousOn (fun x => time x s) (p.data J R N w).box)
    (hr : ContinuousOn (p.residual J R (p.ω he) (σ B R) time) (p.data J R N w).box)
    (hc : ∀ x ∈ (p.data J R N w).box, p.Short J he x (time x) ∧
      Wiring.ResidualBound I B.α 0 0 (p.residual J R (p.ω he) (σ B R) time x)
        (ρ * Scale.eps J)) :
    ∃ c, p.Solved he J (η/16) b time c := by
  have hχ : 0 < η/16 := by positivity
  have hT := fixedTransfer_continuousOn B.β B.E (p.ω he) (σ B R) ht
  obtain ⟨u,c,_,hcon,hu⟩ := hs (p.boundary he (η/16) b time)
    (p.residual J R (p.ω he) (σ B R) time)
    (p.boundary_continuous he hχ hb ht) hr
    (fun x _ s i v => Clipping.clampedBoundary_le (selected_unit p.route s i)
      _ _ _ _ _ _ _ v) (fun x _ => p.boundary_close he hη b time x)
    (fun x hx => (hc x hx).2)
  refine ⟨c, ?_, fun x hx => (hc x hx).1, ?_, fun x hx => (hu x hx).2.2.2.2,
    fun x hx => (hu x hx).2.2.1, fun x hx => (hu x hx).2.2.2.1, ?_⟩
  · exact Clipping.exists_cappedFixed (D := p.data J R N w)
      (T := p.transfers he time) (g := p.factors he time)
      (e := selected p.route) hb (p.box_nonempty he hD)
      (fun j => Scale.rad_pos _ _ _ _ j) hcon hT
      (fixedTransfer_symm_continuousOn B.β B.E (p.ω he) (σ B R) ht)
      (PhysicalBand.divisors_continuousOn hT p.route K)
      (fun x _ => PhysicalBand.divisors_ge p.route K (p.transfers he time x))
      (fun x hx => (hu x hx).2.2.1) (fun x hx => (hu x hx).2.2.2.1)
      (fun x hx => p.slow_of_short he (hc x hx).1)
  · intro x hx
    rw [(hu x hx).1]
    exact p.stepControl_of_residual (hc x hx).1 (hu x hx).2.1.recurrence
  · intro x hx ha
    exact (hu x hx).2.1.starts (x := x) (fun s i hi => by rw [← (hu x hx).1]; exact ha s i hi)


theorem eventually_solved (hb : 0 < b) :
    ∃ (η : ℝ) (n : ℕ) (C : ℝ), 0 < η ∧ 0 < C ∧ PhysicalEstimate p η n C ∧
    ∀ᶠ J : ℕ in atTop, ∀ {R N : ℕ} {w : ℕ → ℕ},
      Real.exp (4 * (J:ℝ)) ≤ R → ∀ he : Frequencies.Admissible R p.freq,
        Causal.Window K (B.base J) w →
          ∃ time : Active.Stops N w, ∃ c, p.Solved he J (η/16) b time c := by
  obtain ⟨η,ρ,n,C,hη,hρ,hC,hu,hs⟩ := ActiveInverse.uniform p
  obtain ⟨D,hD,hd⟩ := hu.physical hC
  refine ⟨η,n,D,hη,hD,hd,?_⟩
  filter_upwards [hs, p.eventually_short_residual hρ] with J hJ hr R N w hR he hw
  obtain ⟨time,ht,hc,hf⟩ := hr (N := N) (w := w) hR he
  have h := hJ R N w hw
  exact ⟨time, p.solve he hη hb h.1 h.2 ht hc hf⟩

#print axioms solve
#print axioms eventually_solved

end Kirchhoff.Gevrey.Pattern
