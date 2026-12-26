module

public import Kirchhoff.Slow.FastFrame
public import Kirchhoff.Slow.FlightSmooth

@[expose] public section

/-!
# Quadratic estimates for the physical fast return

The fast component is the signed high-pair value at the first positive
hit of the rotating flight. This file changes coordinates to the source
and target frames, and to the real pendulum phase, before taking the
Taylor remainder about each point of a coded planar orbit.
-/

noncomputable section

namespace Kirchhoff.Slow.FastFlight

open Certificate.Symbolic Increments Filter
open scoped Topology ContDiff

/-- Signed physical return in frame coordinates on a directed edge. -/
def T (s : Section.Side) (δ : ℝ) : Label → FastRemainder.Datum → Pair :=
  framed (Flight.fast s δ)

/-- Remainder from the planar orbit, with its nominal differential
removed and its slow correction clipped. -/
def Q (c : ContDiffBump (0 : ℝ)) (s : Section.Side) (δ ε : ℝ) (ij : Label) :
    Pair → Pair → Pair → Pair :=
  FastRemainder.Q c (T s δ ij) (H ij) ε

theorem T_zero (s : Section.Side) (δ : ℝ) (ij : Label)
    {a : Pair} (ha : ‖a‖ ≤ Certificate.Section.radius) (η : Pair) :
    T s δ ij (0, a, η) = H ij a :=
  congrArg (coords ij.2) (Flight.fast_zero s δ ij.1 (chart_inBox (i := ij.1) (z := a) ha) (unphase η))

theorem recover {c : ContDiffBump (0 : ℝ)} (s : Section.Side) (δ ε : ℝ)
    (ij : Label) (a : Pair) {η : Pair} (hη : ‖η‖ ≤ c.rIn) :
    chart ij.2 (absolute c (T s δ) ε ij a η) =
      Flight.fast s δ ij.1 (ε, chart ij.1 a, unphase η) := by
  rw [absolute_inner _ _ _ _ hη, T, framed, chart_coords]

theorem eligible (c : ContDiffBump (0 : ℝ)) (s : Section.Side) (δ : ℝ) :
    ∃ R > Certificate.Section.radius, ∀ ij,
      FastRemainder.Return c (T s δ ij) (H ij) R :=
  eligible_of c (F := Flight.fast s δ)
    (fun i _ hp hq => Flight.fast_smooth_of_pos s δ i hp hq)
    (fun i _ hp hq => Flight.fast_zero_of_pos s δ i hp hq)
    (fun i _ hp hq => Flight.fast_first_of_pos s δ i hp hq)

set_option maxRecDepth 4096 in
/-- The detuning threshold and all derivative bounds are independent of
the itinerary and the positions of its block boundaries. -/
theorem uniform_tube (c : ContDiffBump (0 : ℝ)) (s : Section.Side) (δ : ℝ) :
    ∃ R > Certificate.Section.radius, ∃ ρ > 0, ∃ L ≥ 0, ∀ ij,
      FastRemainder.Uniform c (T s δ ij) (H ij) R ρ L := by
  obtain ⟨R, hR, ht⟩ := eligible c s δ
  exact ⟨R, hR, FastRemainder.uniform_table ht⟩

set_option maxRecDepth 4096 in
theorem uniform (c : ContDiffBump (0 : ℝ)) (s : Section.Side) (δ : ℝ) :
    ∃ L ≥ 0, ∀ M : ℝ, ∀ᶠ ε : ℝ in 𝓝 0, ∀ ij a, ‖a‖ ≤ Certificate.Section.radius →
      FastRemainder.FastBounds (Q c s δ ε ij a) ε M L := by
  obtain ⟨R, hR, ht⟩ := eligible c s δ
  exact FastRemainder.fast_table hR ht

end Kirchhoff.Slow.FastFlight
