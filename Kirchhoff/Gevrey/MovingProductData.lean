module

public import Kirchhoff.Gevrey.MovingSpectrum
public import Kirchhoff.Cascade.BandTransport
public import Kirchhoff.Gevrey.CausalAngles
public import Mathlib.Order.Filter.Curry

@[expose] public section

/-!
# Individual halves with varying period matrices

As in Xu's half-stay model, index both halves by distance from the cut.
The outgoing array uses the inverse returns. Its flight is included only
after reversing the array to go back to chronological order.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open Cascade.BandTransport MovingSpectrum Finset Filter
open scoped Topology Classical

/-- Sum of successive differences on a block containing n returns.
It does not use the entry just past the block. -/
def variation (A : ℕ → Op) (r n : ℕ) : ℝ :=
  ∑ j ∈ range (n-1), ‖A (r+j) - A (r+j+1)‖

/-- The new entries supplied by one trajectory. -/
structure Half where
  count : ℕ
  A : ℕ → Op
  flight : Op

namespace Half

/-- Remove the fixed connecting tail on the right of each true return.
The value at and after the terminal index is chosen to simplify sums of
variations. It is never used as a return. -/
def W (H : Half) (d : Data) (j : ℕ) : Op :=
  if j < H.count then H.A j * adjugate (d.A j) * d.target else d.target

def b (H : Half) (d : Data) (j : ℕ) := root (H.W d j)
def g (H : Half) (d : Data) (j : ℕ) := |H.b d j|

def phase (H : Half) (d : Data) : ℝ :=
  ∑ j ∈ range H.count, Elliptic.angle (H.W d j)

/-- Signed normalized factors in the order of indexing. -/
def factors (H : Half) (d : Data) := scaled H.A (H.b d)

/-- Signed normalized transfer in chronological order. -/
def signed (H : Half) (d : Data) : Op :=
  if d.out then H.flight * backwards (H.factors d) 0 H.count
  else segment (H.factors d) 0 H.count

/-- The return list in order of indexing, with positive divisors. -/
def returns (H : Half) (d : Data) : Arcs := ⟨H.count, H.A, H.g d⟩

/-- Chronological order, including the central flight on the outgoing side. -/
def arcs (H : Half) (d : Data) : Arcs :=
  if d.out then (H.returns d).reverse.append (Arcs.single H.flight)
  else H.returns d

end Half

/-- Nominal model evaluated at a given angle in the original time direction. -/
def model (d : Data) (t : ℝ) : Op :=
  if d.hyper then BandLimit.rank d.limit.v d.limit.w
  else if d.out then d.limit.D * Elliptic.turn (Elliptic.J d.U) t
  else Elliptic.turn (Elliptic.J d.U) t * d.limit.D

theorem model_eq_half (p : Route) (phase : Causal.Phases) (i : Label) (r : ℕ) :
    model (p.data i r) (phase i r) = Causal.half p.model phase i r := by
  by_cases ho : r % 2 = 0 <;>
    simp [model, Route.model, Route.H, Causal.half, Data.hyper, Route.data, ho]

/-- Along this filter the cut depth is fixed first, then the physical family
tends to its limit. -/
def deep {ι : Type*} (l : Filter ι) : Filter (ℕ × ι) := (atTop : Filter ℕ).curry l

/-- Uniform hypotheses over arbitrary choices of the count, cutoffs and
clipped solutions. The last condition is small total variation on deep tails
after taking the physical limit at each fixed depth. -/
structure Family {ι : Type*} (l : Filter ι) (d : Data) (H : ι → Half) : Prop where
  valid : Valid d
  count : Tendsto (fun i => (H i).count) l atTop
  det : ∀ᶠ i in l, ∀ j < (H i).count, ((H i).A j).det = 1
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j < (H i).count, ‖(H i).A j - d.A j‖ ≤ ε
  flight : d.out → Tendsto (fun i => (H i).flight) l (𝓝 d.flight)
  tv : Tendsto (fun z => variation (H z.2).A z.1 ((H z.2).count - z.1)) (deep l) (𝓝 0)

end Kirchhoff.Gevrey.MovingProduct
