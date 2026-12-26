module

public import Kirchhoff.Gevrey.Problem
public import Kirchhoff.Gevrey.ScaleBox

@[expose] public section

/-!
# The observations retained for the causal comparison

These conditions refer only to the actual finite table and the signed
transfer list. They make no reference to the particular Brouwer map.
-/

noncomputable section

namespace Kirchhoff.Gevrey

open Cascade Trial MarkedFrames Trial.ArcTable Filter
open Gluing (Pair)

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {η χ b M : ℝ}
  {p : Pattern B K}

namespace Orbit
variable (o : Orbit p)

abbrev divisors := PhysicalBand.divisors (w := o.w) p.route K o.transfer
abbrev direction := selected (N := o.N) (w := o.w) p.route
abbrev phase := PhysicalBand.phase p.route o.w o.transfer
def run : Causal.Run := ⟨o.w, o.N, o.phase⟩

def line (b : ℝ) : ActiveInverse.Boundary o.N o.w :=
  fun s i => Clipping.boundary b K o.transfer o.divisors s i (o.direction s i)

structure Standard (b : ℝ) : Prop where
  starts : ActiveInverse.Starts p o.x
  selected : ActiveInverse.SelectedOf (o.line b) o.x
  value : ∀ s i, o.x s i =
    Clipping.propagate b (fun j => o.transfer j i) (o.divisors (anchor s i) i)
      (outerStamp K (anchor s i) i) (stamp (anchor s i))
      (o.direction (anchor s i) i) (o.x (anchor s i) i) (stamp s)

/-- The three transfer estimates needed to remove the auxiliary caps. -/
structure Safe (χ b M : ℝ) : Prop where
  prefixes : Clipping.PrefixBounds K o.transfer o.divisors M
  defect : Clipping.DefectBounds K o.transfer o.divisors o.direction (χ*b)
  far : Clipping.FarBounds (w := o.w) K o.transfer
    (fun j => Real.exp (B.ξ * B.H o.J j))

theorem line_le (b : ℝ) (s : Node o.N o.w) (i : Mode o.N) (v : Pair) :
    ‖o.line b s i v‖ ≤ ‖v‖ :=
  Clipping.row_le (selected_unit p.route s i) _ _ _ _ _ _

theorem line_close (hη : 0 < η) (hb : 0 < b) (hb' : b ≤ 1) (hs : o.Safe (η/16) b M) :
    ActiveInverse.Close p.route (o.line b) η := by
  have hχ : 0 < η/16 := by positivity
  have hc := Clipping.WithinClamp.of_defect hχ hb hb' (selected_unit p.route) hs.defect
  intro s he i ha hp
  have h := Clipping.clampedBoundary_close hχ (selected_unit p.route s i)
    b K o.transfer o.divisors s i
  rw [Clipping.clampedBoundary, Clipping.clampedRow_eq hχ (hc s he i ha hp)] at h
  exact h.trans (by linarith)

end Orbit


namespace Pattern.Solved

variable {he : Frequencies.Admissible R p.freq} {time : Active.Stops N w}
  {c : Table N w Pair → Table N w Pair}
  (h : p.Solved he J χ b time c) (hR : Real.exp (4 * (J:ℝ)) ≤ R) (hN : 0 < N)
  (hw : Causal.Window K (B.base J) w)

def orbit {x : Table N w Pair} (hx : p.Capped he J χ b time c x) : Orbit p :=
  ⟨J,R,N,w,hR,hN,hw,he,x,time x,hx.box,h.short x hx.box,
    p.activeExact_of_stepControl (h.control x hx.box) (fun _ _ hi => hx.fixed.active hi)⟩

abbrev Runs (p : Pattern B K) (he : Frequencies.Admissible R p.freq) (J : ℕ)
    (b : ℝ) (time : Active.Stops N w) (c : Table N w Pair → Table N w Pair) :=
  (p.problem he J time c).Run he.embedding R B.a B.β B.E b K

include h in
theorem capped (x : Runs p he J b time c) : p.Capped he J χ b time c x.val :=
  x.property.2.toCappedFixed x.property.1 (fun j => Scale.rad_pos _ _ _ _ j)
    (h.bounds _ x.property.1) (h.selected _ x.property.1)

end Pattern.Solved

end Kirchhoff.Gevrey
