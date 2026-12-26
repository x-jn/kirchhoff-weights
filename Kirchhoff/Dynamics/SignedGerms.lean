module

public import Kirchhoff.Slow.Landing
public import Kirchhoff.Slow.TripleFlight
public import Kirchhoff.Slow.RawOrbit

@[expose] public section

/-!
# Signed flight germs of the split system

The signed chart keeps the same sign on both members of the duplicated pair.
Successive chart signs cancel the restoration at the end of each flight.
-/

noncomputable section

namespace Kirchhoff.SignedGerms

open Slow Filter
open scoped Topology ContDiff
open Itinerary (Node)
open PhysicalLift (Order signs pack)
open TripleFlight (orientation)
open Section (Side)
open RawOrbit (Space)

/-- Physical chart of a signed hit in either ordering of the three modes. -/
def X (σ : PhysicalLift.Order) (s : Section.Side) (β E ε : ℝ)
    (e : Fin 3 → ℝ) (z : RawOrbit.Space) : PhysicalLift.Triple :=
  Modal.reflectPairs e (PhysicalLift.pack σ (Rotation.lift ε (Section.embed s β E (ε,z))))

/-- Duration on the slice of fixed detuning. -/
def τ (s : Side) (δ ε : ℝ) (z : Space) : ℝ := Flight.duration s δ (ε, z)

/-- The unmodified return in the original coordinates. -/
def F (s : Side) (δ ε : ℝ) (i : Node) : Space → Space :=
  RawOrbit.raw (Flight.fast s δ) (fun _ => Flight.increment s δ) ε i

def freq (σ : Order) (s : Side) (δ ε : ℝ) : Fin 3 → ℝ :=
  PhysicalLift.frequencies σ (Flight.ν s) (Flight.μ s) δ ε

/-- The ordering is fixed for the entire sequence of signed hits. -/
def chart (σ : Order) (s : Side) (ε : ℝ) (l : ℤ → Node) (n : ℤ) : Space → PhysicalLift.Triple :=
  X σ s Flight.β Flight.level ε (orientation σ s l n)

variable {s : Side} {δ ε : ℝ} {z : Space}

private theorem slice (ε : ℝ) : ContDiff ℝ ∞ (fun y : Space => (ε, y)) :=
  contDiff_const.prodMk contDiff_id

theorem duration_smooth (h : Flight.Good s δ (ε,z)) :
    ContDiffAt ℝ ∞ (τ s δ ε) z :=
  h.timeSmooth.comp (f := fun y : Space => (ε,y)) z (slice ε).contDiffAt

theorem duration_continuous (h : Flight.Good s δ (ε,z)) : ContinuousAt (τ s δ ε) z :=
  (duration_smooth h).continuousAt

theorem duration_pos (h : Flight.Good s δ (ε,z)) : 0 < τ s δ ε z := h.flight.spec.pos

theorem return_smooth (i : Node) (h : Flight.Good s δ (ε,z)) :
    ContDiffAt ℝ ∞ (F s δ ε i) z := by
  have hx := (h.fast_smooth i).comp (f := fun y : Space => (ε,y)) z (slice ε).contDiffAt
  have hv := h.incrementSmooth.comp (f := fun y : Space => (ε,y)) z (slice ε).contDiffAt
  exact hx.prodMk (contDiffAt_snd.add (hv.const_smul ε))

theorem chart_energy (σ : Order) (l : ℤ → Node) (n : ℤ)
    (h : Section.Valid s Flight.β Flight.level (ε,z)) :
    Modal.energy Flight.β (chart σ s ε l n z) = Flight.level := by
  rw [chart, X, Modal.energy_reflect (TripleFlight.orientation_sq σ s l n), PhysicalLift.energy_pack]
  exact h.fixed

/-- The restored return in lifted coordinates gives the next signed physical
hit, with no further time or sign correction. -/
theorem hit (σ : Order) (l : ℤ → Node) (n : ℤ)
    (h : Flight.Landing s δ (l n) (ε,z)) :
    Modal.flow Flight.β (freq σ s δ ε) (chart σ s ε l n z) (τ s δ ε z) =
      chart σ s ε l (n+1) (F s δ ε (l n) z) := by
  have hr : pack σ (Rotation.lift ε (Section.embed s Flight.β Flight.level (ε,F s δ ε (l n) z))) =
      Modal.reflectPairs (signs σ s (l n)) (Modal.flow Flight.β (freq σ s δ ε)
        (pack σ (Rotation.lift ε (Section.embed s Flight.β Flight.level (ε,z)))) (τ s δ ε z)) :=
    h.physical σ
  unfold chart X
  rw [Modal.flow_reflect (TripleFlight.orientation_sq σ s l n), TripleFlight.orientation_succ,
    Modal.reflect_mul, hr, Modal.reflect_involution (PhysicalLift.signs_sq σ s (l n))]

theorem hit_germ (σ : Order) (l : ℤ → Node) (n : ℤ)
    (h : ∀ᶠ y in 𝓝 z, Flight.Landing s δ (l n) (ε,y)) :
    ∀ᶠ y in 𝓝 z, Modal.flow Flight.β (freq σ s δ ε) (chart σ s ε l n y) (τ s δ ε y) =
      chart σ s ε l (n+1) (F s δ ε (l n) y) :=
  h.mono fun _ hy => hit σ l n hy

theorem landing_slice {i : Node}
    (h : ∀ᶠ d in 𝓝 ((ε,z) : Arc.Data), Flight.Landing s δ i d) :
    ∀ᶠ y in 𝓝 z, Flight.Landing s δ i (ε,y) :=
  ((slice ε).continuous.continuousAt (x := z)).eventually h

theorem physical_germ (σ : Order) (l : ℤ → Node) (n : ℤ)
    (h : ∀ᶠ d in 𝓝 ((ε,z) : Arc.Data), Flight.Landing s δ (l n) d) :
    ∀ᶠ y in 𝓝 z, Modal.flow Flight.β (freq σ s δ ε) (chart σ s ε l n y) (τ s δ ε y) =
      chart σ s ε l (n+1) (F s δ ε (l n) y) :=
  hit_germ σ l n (landing_slice h)

/-- A fixed choice of sign at the initial marked section propagates along
the entire two-sided lifted orbit. -/
def signedChart (σ : Order) (s : Side) (ε : ℝ) (l : ℤ → Node) (e : Fin 3 → ℝ)
    (n : ℤ) (z : Space) : PhysicalLift.Triple :=
  Modal.reflectPairs e (chart σ s ε l n z)

theorem signedChart_eq (σ : Order) (s : Side) (ε : ℝ) (l : ℤ → Node) (e : Fin 3 → ℝ)
    (n : ℤ) :
    signedChart σ s ε l e n = X σ s Flight.β Flight.level ε (e * orientation σ s l n) := by
  funext z
  exact (Modal.reflect_mul e (orientation σ s l n) _).symm

theorem signed_orientation_sq (σ : Order) (s : Side) (l : ℤ → Node)
    {e : Fin 3 → ℝ} (he : ∀ k, e k ^ 2 = 1) (n : ℤ) (k : Fin 3) :
    (e * orientation σ s l n) k ^ 2 = 1 := by
  rw [Pi.mul_apply, mul_pow, he, TripleFlight.orientation_sq, one_mul]

theorem signed_hit_germ (σ : Order) (l : ℤ → Node) (n : ℤ) {e : Fin 3 → ℝ}
    (he : ∀ k, e k ^ 2 = 1) (h : ∀ᶠ y in 𝓝 z, Flight.Landing s δ (l n) (ε,y)) :
    ∀ᶠ y in 𝓝 z, Modal.flow Flight.β (freq σ s δ ε) (signedChart σ s ε l e n y) (τ s δ ε y) =
      signedChart σ s ε l e (n+1) (F s δ ε (l n) y) := by
  filter_upwards [hit_germ σ l n h] with y hy
  unfold signedChart
  rw [Modal.flow_reflect he, hy]

end Kirchhoff.SignedGerms
