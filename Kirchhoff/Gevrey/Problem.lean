module

public import Kirchhoff.Gevrey.ActiveInversePattern
public import Kirchhoff.Gevrey.ActiveInverseAligned
public import Kirchhoff.Gevrey.FixedResidualUniform
public import Kirchhoff.Gevrey.FixedArcsClipping
public import Kirchhoff.Gevrey.PhysicalBand
public import Kirchhoff.Gevrey.ClippingPhysical

@[expose] public section

/-!
# Finite table problems at the logarithmic clock

Define a common system for comparison and for removal of the two
auxiliary caps. Only the choice of times and the active solution are
unknown in its definition. All passive factors are functions of the
physical arc, the endpoint and the prescribed finite list of profiles.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Pattern

open Cascade Trial Trial.ArcTable MarkedFrames EdgeTypes Filter
open Gluing (Pair)
open ActiveInverse (Boundary rowsOf targetsOf)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {η χ b : ℝ}
  (p : Pattern B K) (he : Frequencies.Admissible R p.freq)

abbrev transfers (time : Active.Stops N w) :=
  fixedTransfer B.β B.E (p.ω he) (σ B R) time

abbrev factors (time : Active.Stops N w) (x : Table N w Pair) :=
  PhysicalBand.divisors (w := w) p.route K (p.transfers he time x)

def boundary (χ b : ℝ) (time : Active.Stops N w) (x : Table N w Pair) : Boundary N w :=
  fun s i => Clipping.clampedBoundary χ b K (p.transfers he time x) (p.factors he time x)
    s i (selected p.route s i)

def problem (J : ℕ) (time : Active.Stops N w) (c : Table N w Pair → Table N w Pair) :
    ClippedProblem N w where
  data := p.data J R N w
  time := time
  corrected := c
  divisors := p.factors he time
  direction := selected p.route
  phase x := PhysicalBand.phase p.route w (p.transfers he time x)

include he in
theorem box_nonempty (heD : (p.data J R N w).EndpointBounds) :
    (p.data J R N w).box.Nonempty :=
  Data.box_nonempty _ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (Far.slowBound_pos _ _ _ _ B.hD).le (fun j i => (he.rho_pos B.ha₀ j i).le) heD

theorem rate_slow (s : Node N w) (i : Mode N) (hi : i.val.1 < gen s) :
    rates (p.ω he) (σ B R) s i ≤ 3 * B.U / 2 := by
  rw [TrialArc.rate_eq B.a he]
  have h := he.scaled_shape B.ha₀ (gen s) i.val (p.bounds i.val).1 (p.bounds i.val).2
  exact h.2.trans (mul_le_of_le_one_right (by have := B.hU; positivity)
    ((div_le_one (pow_pos B.ha₀ _)).mpr (pow_le_pow_right₀ B.ha.le hi.le)))

theorem slow_of_short {x : Table N w Pair} {time : Active.Stops N w}
    (h : p.Short J he x (time x)) :
    Clipping.Slow (p.data J R N w) (p.transfers he time x) := by
  refine Clipping.Slow.of_fixedControl B.hβ.1 (fun s _ _ => (h.bounds s).control)
    (fun s t hs => ⟨(half_pos B.hd).le.trans (h.flight s t hs).duration.1,
      (h.flight s t hs).duration.2⟩) (p.rate_slow he) ?_ ?_
  · exact fun s i _ => (TrialArc.rate_eq B.a he s i).le
  · exact le_add_of_nonneg_right zero_le_one


theorem boundary_continuous (hχ : 0 < χ) (hb : 0 < b) {time : Active.Stops N w}
    (ht : ∀ s t, Step s t → ContinuousOn (fun x => time x s) (p.data J R N w).box) :
    ContinuousOn (p.boundary he χ b time) (p.data J R N w).box := by
  have hT := fixedTransfer_continuousOn B.β B.E (p.ω he) (σ B R) ht
  exact continuousOn_pi.mpr fun s => continuousOn_pi.mpr fun i =>
    Clipping.continuousOn_clampedBoundary (T := p.transfers he time) (g := p.factors he time)
      hχ hb hT (PhysicalBand.divisors_continuousOn hT p.route K)
      (fun x _ => PhysicalBand.divisors_ge p.route K (p.transfers he time x)) K s i
      (selected_unit p.route s i)

theorem boundary_close (hη : 0 < η) (b : ℝ) (time : Active.Stops N w) (x : Table N w Pair) :
    ActiveInverse.Close p.route (p.boundary he (η/16) b time x) η := by
  intro s _ i _ _
  exact (Clipping.clampedBoundary_close (show 0 < η/16 by positivity) (selected_unit p.route s i)
    b K (p.transfers he time x) (p.factors he time x) s i).trans (by linarith)

abbrev Capped (J : ℕ) (χ b : ℝ) (time : Active.Stops N w)
    (c : Table N w Pair → Table N w Pair) :=
  Clipping.CappedFixed (p.data J R N w) χ b K (p.transfers he time)
    (p.factors he time) (selected p.route) c


/-- The active correction, including its initial row, is uniform on the
whole trial box. The statement already includes existence via Brouwer. -/
structure Solved (J : ℕ) (χ b : ℝ) (time : Active.Stops N w)
    (c : Table N w Pair → Table N w Pair) : Prop where
  witness : ∃ x, p.Capped he J χ b time c x
  short : ∀ x ∈ (p.data J R N w).box, p.Short J he x (time x)
  control : ∀ x ∈ (p.data J R N w).box, ∀ s t, Step s t →
    FixedStepControl B.β B.E (B.d/2) B.D (p.ω he) (σ B R) x (c x) s t (time x s)
  external : ∀ x ∈ (p.data J R N w).box,
    Clipping.ExternalBounds (fun j => B.rad J j ^ 4) (c x)
  bounds : ∀ x ∈ (p.data J R N w).box, ActiveBounds (p.data J R N w) (c x)
  selected : ∀ x ∈ (p.data J R N w).box,
    Clipping.ClampedSelected χ b K (p.transfers he time x) (p.factors he time x)
      (MarkedFrames.selected p.route) (c x)
  initial : ∀ x ∈ (p.data J R N w).box,
    (∀ s : Node N w, ∀ i : Mode N, i.val ∈ activeAt (edge s) → x s i = c x s i) →
    ActiveInverse.Starts p x

end Kirchhoff.Gevrey.Pattern
