module

public import Kirchhoff.Slow.TripleAxis
public import Kirchhoff.Slow.Landing

@[expose] public section

/-!
# The exact physical orbit of a lifted return sequence

The inputs are the first-flight properties and the recurrence on the
original four coordinates of the section. The elapsed times, initial
states, energy and required modal signs are determined by this input.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Kirchhoff.Slow.TripleFlight

open Itinerary (Node)
open Section (Side)
open PhysicalLift
open Coordinates (Pair Point)
open Flight (ν μ)

def times (s : Side) (δ ε : ℝ) (z : ℤ → Point) (n : ℤ) : ℝ :=
  Flight.duration s δ (ε, z n)

/-- A sequence of actual lifted first returns. -/
structure Orbit (s : Side) (δ ε : ℝ) (l : ℤ → Node) (z : ℤ → Point) : Prop where
  landing : ∀ n, Flight.Landing s δ (l n) (ε, z n)
  next : ∀ n, z (n+1) = (Flight.step s δ (l n) (ε, z n)).2

variable {s : Side} {δ ε : ℝ} {l : ℤ → Node} {z : ℤ → Point}

theorem Orbit.time_pos (h : Orbit s δ ε l z) (n : ℤ) : 0 < times s δ ε z n :=
  (h.landing n).flight.spec.pos

theorem Orbit.signed (h : Orbit s δ ε l z) (σ : Order) :
    Signed σ s l Flight.β (freq σ s δ ε) (initial σ s ε ∘ z) (times s δ ε z) := by
  intro n
  have hp : initial σ s ε (z (n+1)) = Modal.reflectPairs (signs σ s (l n))
      (Modal.flow Flight.β (freq σ s δ ε) (initial σ s ε (z n)) (times s δ ε z n)) := by
    rw [h.next n]
    exact (h.landing n).physical σ
  simp only [Function.comp_apply, hp, Modal.reflect_involution (signs_sq σ s (l n))]

theorem Orbit.physical_arc (h : Orbit s δ ε l z) (σ : Order) (n : ℤ) {t : ℝ}
    (ht : t ∈ Icc 0 (times s δ ε z n)) :
    Modal.flow Flight.β (freq σ s δ ε) (initial σ s ε (z 0)) (clock (times s δ ε z) n + t) =
      Modal.reflectPairs (orientation σ s l n)
        (pack σ (Rotation.lift ε (Flight.arc s δ (ε, z n) t))) := by
  have hs := (h.landing n).flight.spec
  have hE := hs.solves.eqOn_flow σ (show t ∈ uIcc 0 (Flight.duration s δ (ε, z n)) by
    rw [uIcc_of_le hs.pos.le]
    exact ht)
  rw [hs.start] at hE
  dsimp only at hE
  rw [hE]
  simpa only [Function.comp_apply, add_sub_cancel_left, initial, freq] using
    (h.signed σ).lift_path n (clock (times s δ ε z) n + t)

theorem Orbit.energy (h : Orbit s δ ε l z) (σ : Order) (t : ℝ) :
    Modal.energy Flight.β (Modal.flow Flight.β (freq σ s δ ε)
      (initial σ s ε (z 0)) t) = Flight.level := by
  rw [Modal.energy_flow]
  exact initial_energy σ _ _ _ (h.landing 0).valid

theorem Orbit.doubled_period (h : Orbit s δ ε l z) (σ : Order)
    {k : ℤ} (hk : 0 < k) (hr : z k = z 0) :
    0 < 2 * clock (times s δ ε z) k ∧
      Function.Periodic (Modal.flow Flight.β (freq σ s δ ε) (initial σ s ε (z 0)))
        (2 * clock (times s δ ε z) k) :=
  (h.signed σ).doubled_period h.time_pos hk (congrArg (initial σ s ε) hr)

/-- At either distinguished endpoint this is exactly the elapsed
time of the corresponding two-mode system. -/
theorem clock_axis (s : Side) (right : Bool) (δ ε : ℝ)
    (hf : 0 < Flight.active s right δ ε 0) {a : ℤ → Pair}
    (ha : ∀ n, a n ∈ Certificate.Physical.allBoxes) :
    clock (times s δ ε (fun n => (a n, axis right))) =
      Certificate.FlightTails.clock (Flight.active s right δ ε) a := by
  have he : times s δ ε (fun n => (a n, axis right)) =
      fun n => Nearby.time (Flight.active s right δ ε) (a n) := by
    funext n
    obtain ⟨i, hi⟩ := Certificate.Physical.mem_allBoxes.mp (ha n)
    exact Flight.duration_axis s right δ ε hf hi
  rw [he]
  rfl

/-- Uniform bounds on the first durations depend only on a fixed bound
for the slow aperture. No periodicity assumption is required. -/
theorem duration_bounds (s : Side) (δ B : ℝ) :
    ∃ d D : ℝ, 0 < d ∧ ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a ∈ Certificate.Physical.allBoxes,
      ∀ η : Pair, ‖η‖ ≤ B → Flight.duration s δ (ε, a, η) ∈ Icc d D := by
  obtain ⟨d, D, hd, hb⟩ := Certificate.Physical.uniform_times
  let K := Certificate.Physical.allBoxes ×ˢ Metric.closedBall (0 : Pair) B
  have hK : IsCompact K := Certificate.Physical.compact_allBoxes.prod
    (isCompact_closedBall _ _)
  let U := Flight.duration s δ ⁻¹' Ioo (d / 2) (D + 1)
  have hU (z : Point) (hz : z ∈ K) : ((0 : ℝ), z) ∈ interior U := by
    obtain ⟨i, hi⟩ := Certificate.Physical.mem_allBoxes.mp hz.1
    have hn : 0 < Coordinates.sq z.1 := lt_trans (by norm_num) hi.high_pair
    have hc := (Flight.duration_smooth_of_pos s δ hi.x_pos hn z.2).continuousAt
    refine mem_interior_iff_mem_nhds.mpr (hc.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_))
    · rw [(Flight.flight_zero_of_pos s δ hi.x_pos hn z.2).duration_eq]
      exact (half_lt_self hd).trans_le (hb _ hz.1).1
    · rw [(Flight.flight_zero_of_pos s δ hi.x_pos hn z.2).duration_eq]
      exact (hb _ hz.1).2.trans_lt (lt_add_one _)
  obtain ⟨r, hr, hu⟩ := Rotation.compact_tube hK isOpen_interior hU
  refine ⟨d / 2, D + 1, half_pos hd, ?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with ε he a ha η hη
  have hp : (ε, a, η) ∈ U :=
    interior_subset (hu ⟨he, ha, by simpa using hη⟩)
  exact ⟨hp.1.le, hp.2.le⟩

end Kirchhoff.Slow.TripleFlight
