module

public import Kirchhoff.Slow.FlightSmooth
public import Kirchhoff.Slow.PhysicalSigns

@[expose] public section

/-!
# Landing on the next lifted section

The unmodified arc crosses the velocity section transversely, with
negative lower position. Sign restoration and energy conservation give
the exact next section state. The statement holds on an open neighborhood
of the full family of reference hits, including both distinguished planes.
-/

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Kirchhoff.Slow.Flight

open Certificate.Physical
open Coordinates (Pair)
open Rotation (State physicalEnergy lift field)
open Arc (Data)
open Section (Side lowPair highPair)
open PlanarArc (index curve)
open PhysicalLift (pack Order)

/-- The lifted return, including its constant detuning coordinate. -/
def step (s : Side) (δ : ℝ) (i : Fin 91) (d : Data) : Data :=
  (d.1, fast s δ i d, d.2.2 + d.1 • increment s δ d)

/-- Time derivative of the lower velocity. -/
def acceleration (s : Side) (δ ε : ℝ) (w : State) : ℝ :=
  (lowPair s (field β (ν s) (μ s) δ ε w)).2

theorem low_deriv (s : Side) {z : ℝ → State} {v : State} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun r => (lowPair s (z r)).2) (lowPair s v).2 t := by
  cases s
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.fst ℝ Pair Pair).hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.fst ℝ Coordinates.Point Pair).hasFDerivAt.comp_hasDerivAt t hz))
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ Coordinates.Point Pair).hasFDerivAt.comp_hasDerivAt t hz)

theorem acceleration_zero (s : Side) (δ : ℝ) (a η : Pair) (t : ℝ) :
    acceleration s δ 0 (curve (index s) a η t) = -c (a, t) * x (a, t) := by
  rw [acceleration, Rotation.field_zero]
  have hd := low_deriv s (PlanarArc.curve_deriv (index s) a η t)
  simp only [PlanarArc.lowPair_curve] at hd
  exact hd.unique (dp a t)

variable {s : Side} {δ : ℝ} {i : Fin 91} {d : Data} {a : Pair}

theorem acceleration_smooth {z : Data → State} (hz : ContDiffAt ℝ ∞ z d)
    (hv : (d.1, z d) ∈ Rotation.valid) (s : Side) (δ : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Data => acceleration s δ w.1 (z w)) d := by
  have hs : ContDiffAt ℝ ∞ (fun w : Data => field β (ν s) (μ s) δ w.1 (z w)) d :=
    Rotation.smooth_field contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_fst hz hv.1.ne' hv.2.ne'
  cases s
  · exact hs.fst.fst.snd
  · exact hs.snd.snd

theorem Good.step_smooth (h : Good s δ d) (i : Fin 91) :
    ContDiffAt ℝ ∞ (step s δ i) d :=
  contDiffAt_fst.prodMk ((h.fast_smooth i).prodMk
    (contDiffAt_snd.snd.add (contDiffAt_fst.smul h.incrementSmooth)))

theorem Exists.deriv (h : Exists s δ d) {t : ℝ} (ht : t ∈ uIcc 0 (duration s δ d)) :
    HasDerivAt (fun r => (lowPair s (arc s δ d r)).2) (acceleration s δ d.1 (arc s δ d t)) t :=
  low_deriv s (h.spec.solves t ht).2

theorem Exists.increment_plane (h : Exists s δ d)
    (hη : d.2.2 = (0, 0) ∨ d.2.2 = (π / 2, 0)) : increment s δ d = 0 := by
  apply h.spec.solves.integrated_plane
  rw [h.spec.start, Section.embed, Section.slow_state]
  exact hη

theorem Good.fixed (h : Good s δ d) :
    physicalEnergy β (lift d.1 (terminal s δ d)) = level := by
  have he := h.flight.spec.solves.energy
  rw [h.flight.spec.start, h.valid.fixed] at he
  exact he

structure Landing (s : Side) (δ : ℝ) (i : Fin 91) (d : Data) : Prop extends Good s δ d where
  startNeg : acceleration s δ d.1 (Section.embed s β level d) < 0
  endPos : 0 < acceleration s δ d.1 (terminal s δ d)
  regular : Section.regular β (step s δ i d) (-(lowPair s (terminal s δ d)).1)

theorem Landing.restore_eq (h : Landing s δ i d) :
    restore s i (terminal s δ d) = Section.embed s β level (step s δ i d) := by
  have he := restore_eq_embed s i (by norm_num [β] : 0 < β)
    (w := terminal s δ d) h.flight.spec.hit (ε := d.1) (by
      rw [h.flight.update]
      exact h.regular) h.fixed
  rw [h.flight.update] at he
  exact he

theorem Landing.physical (h : Landing s δ i d) (σ : Order) :
    pack σ (lift d.1 (Section.embed s β level (step s δ i d))) =
      Modal.reflectPairs (PhysicalLift.signs σ s i)
        (Modal.flow β (PhysicalLift.frequencies σ (ν s) (μ s) δ d.1)
          (pack σ (lift d.1 (Section.embed s β level d))) (duration s δ d)) := by
  rw [← h.restore_eq, ← h.flight.spec.start]
  exact h.flight.spec.solves.restore_flow σ s i

theorem Landing.terminal_neg (h : Landing s δ i d) : (lowPair s (terminal s δ d)).1 < 0 :=
  neg_pos.mp h.regular.1

theorem Landing.initial_deriv (h : Landing s δ i d) :
    ∃ v < 0, HasDerivAt (fun t => (lowPair s (arc s δ d t)).2) v 0 :=
  ⟨_, by rw [h.flight.spec.start]; exact h.startNeg, h.flight.deriv left_mem_uIcc⟩

theorem Landing.final_deriv (h : Landing s δ i d) :
    ∃ v > 0, HasDerivAt (fun t => (lowPair s (arc s δ d t)).2) v (duration s δ d) :=
  ⟨_, h.endPos, h.flight.deriv right_mem_uIcc⟩

theorem landing_of_pos (s : Side) (δ : ℝ) (i : Fin 91) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) : Landing s δ i (0, a, η) := by
  have hf := flight_zero_of_pos s δ hz hq η
  have hx := (time_spec_of_pos (z := a) hz).2.2.1
  refine ⟨smooth_of_pos s δ hz hq η, ?_, ?_, ?_⟩
  · rw [← hf.start, acceleration_zero, x_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (c_pos _)) hz
  · rw [hf.terminal_eq, acceleration_zero]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (c_pos _)) hx
  · apply Section.regular_zero (by norm_num [β])
    rw [hf.terminal_eq, PlanarArc.lowPair_curve]
    exact neg_pos.mpr hx

theorem Landing.near (h : Landing s δ i d) :
    ∀ᶠ w in 𝓝 d, Good s δ w → Landing s δ i w := by
  have hv : (d.1, Section.embed s β level d) ∈ Rotation.valid := by
    rw [← h.flight.spec.start]
    exact (h.flight.spec.solves _ left_mem_uIcc).1
  have h₀ := (acceleration_smooth (h.valid.smooth.of_le (by simp)) hv s δ).continuousAt
  have h₁ := (acceleration_smooth h.terminalSmooth
    (h.flight.spec.solves _ right_mem_uIcc).1 s δ).continuousAt
  have hx : ContinuousAt (fun w => -(lowPair s (terminal s δ w)).1) d := by
    cases s
    · exact h.terminalSmooth.continuousAt.fst.fst.fst.neg
    · exact h.terminalSmooth.continuousAt.snd.fst.neg
  have hc := (h.step_smooth i).continuousAt
  have hm : ∀ᶠ w in 𝓝 d, ((step s δ i w).1 * (step s δ i w).2.2.2) ^ 2 <
      β * (-(lowPair s (terminal s δ w)).1) ^ 4 :=
    ((hc.fst.mul hc.snd.snd.snd).pow 2).eventually_lt
      (continuousAt_const.mul (hx.pow 4)) h.regular.2
  filter_upwards [h₀.eventually_lt continuousAt_const h.startNeg,
    continuousAt_const.eventually_lt h₁ h.endPos,
    continuousAt_const.eventually_lt hx h.regular.1, hm] with w h₀ h₁ hx hm hw
  exact ⟨hw, h₀, h₁, hx, hm⟩

theorem landing_near (s : Side) (δ : ℝ) (i : Fin 91) (hz : a ∈ domain)
    (hq : 0 < Coordinates.sq a) (η : Pair) :
    ∀ᶠ d in 𝓝 ((0, a, η) : Data), Landing s δ i d :=
  (good_near s δ hz hq η).mp (landing_of_pos s δ i hz hq η).near

/-- The detuning interval is independent of the chosen initial point in
the compact set, the label and the choice of local flow extension. -/
theorem landing_compact (s : Side) (δ : ℝ) {K : Set Coordinates.Point}
    (hK : IsCompact K) (hz : ∀ z ∈ K, z.1 ∈ domain)
    (hq : ∀ z ∈ K, 0 < Coordinates.sq z.1) :
    ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ r → ∀ z ∈ K,
      ∀ᶠ d in 𝓝 ((ε, z) : Data), ∀ i : Fin 91, Landing s δ i d := by
  let U := interior {d | ∀ i : Fin 91, Landing s δ i d}
  have h0 (z : Coordinates.Point) (h : z ∈ K) : (0, z) ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    exact eventually_all.mpr fun i => landing_near s δ i (hz z h) (hq z h) _
  obtain ⟨r, hr, hu⟩ := Rotation.compact_tube hK isOpen_interior h0
  exact ⟨r, hr, fun ε he z h => mem_interior_iff_mem_nhds.mp (hu ⟨abs_le.mp he, h⟩)⟩

theorem landing_boxes (s : Side) (δ M : ℝ) :
    ∃ r > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ r → ∀ a ∈ Section.boxes, ∀ η : Pair, ‖η‖ ≤ M →
      ∀ᶠ d in 𝓝 ((ε, a, η) : Data), ∀ i : Fin 91, Landing s δ i d := by
  have hK := Section.compact_boxes.prod (isCompact_closedBall (0 : Pair) M)
  obtain ⟨r, hr, hu⟩ := landing_compact s δ hK (by
    intro z hz
    obtain ⟨_, h⟩ := Section.in_box_of_mem hz.1
    exact h.x_pos) (by
    intro z hz
    obtain ⟨_, h⟩ := Section.in_box_of_mem hz.1
    exact lt_trans (by norm_num) h.high_pair)
  exact ⟨r, hr, fun ε he a ha η hη => hu ε he (a, η) ⟨ha, by simpa using hη⟩⟩

end Kirchhoff.Slow.Flight
