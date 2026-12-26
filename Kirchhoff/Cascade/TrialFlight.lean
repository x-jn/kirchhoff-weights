module

public import Kirchhoff.Cascade.TrialArc
public import Kirchhoff.Cascade.TrialStop
public import Kirchhoff.Cascade.MatchedTable

@[expose] public section

/-!
# The simultaneous stopping rule for the trial flow

An ideal arc specifies a small interval in which the destination oscillator
has a positive velocity. We keep each quantitative estimate at the actual
crossing, including a coefficient estimate on the common time interval.
-/

noncomputable section

namespace Kirchhoff.Cascade

open Trial ShortArcs Modal Set
open Gluing (Pair Correction)

variable {N : ℕ} {w : ℕ → ℕ} {s t : Node N w}

/-- View the outgoing marked oscillator in the input active set. -/
def Trial.Step.targetMark (h : Step s t) : ↥(activeModes s) :=
  ⟨markMode t, by rw [h.activeModes_eq]; exact (activeMark t).property⟩

@[simp] theorem Trial.Step.targetMark_val (h : Step s t) :
    h.targetMark.val = markMode t := rfl

namespace TrialArc

/-- The ideal crossing and the closed window used to distinguish it from
possible earlier returns. -/
structure Window (β E l u v r : ℝ) (x : Table N w Pair) {s t : Node N w}
    (h : Step s t) (η : ↥(activeModes s) → ℝ) (τ : ℝ) : Prop where
  bounds : Icc (τ-r) (τ+r) ⊆ Icc l u
  zero : (ideal β E x s η τ).1 h.targetMark = 0
  velocity : ∀ z ∈ Icc (τ-r) (τ+r), v ≤ (ideal β E x s η z).2 h.targetMark

/-- State comparison constant on the whole interval. -/
abbrev tubeFactor (β E H T m : ℝ) : ℝ :=
  activeFactor β (ceiling β E) H T ((β + E + 3) / m)

/-- State comparison constant at the two respective crossings. -/
abbrev hitFactor (β E H T m ν v : ℝ) : ℝ :=
  stopFactor β (ceiling β E) H T ((β + E + 3) / m) ν v

/-- Bounds for the actual stopping time `d` relative to the ideal time `τ`
and the actual output relative to the ideal active output. -/
structure Flight (β E H T m ν v r ε l u : ℝ) (ω : Mode N → ℝ) (σ : ℕ → ℝ)
    (x : Table N w Pair) (s t : Node N w) (η : ↥(activeModes s) → ℝ) (τ d : ℝ) : Prop where
  duration : d ∈ Icc l u
  window : d ∈ Ioo (τ-r) (τ+r)
  positive : 0 < Mark.margin β E (B x) (G x) (markMode s) (x s)
  zero : (localArc β E ω σ x s d).1 (markMode t) = 0
  velocity : v / 2 ≤ (localArc β E ω σ x s d).2 (markMode t)
  time_error : |d - τ| ≤ tubeFactor β E H T m * ε / (ν * (v / 2))
  state_error : ‖restrict (activeModes s) (localArc β E ω σ x s d) - ideal β E x s η τ‖ ≤
    hitFactor β E H T m ν v * ε
  coeff_error : |Modal.coeff (β - B x) (localArc β E ω σ x s d) - Modal.coeff β (ideal β E x s η τ)| ≤
    (6 * (ceiling β E + 2) * hitFactor β E H T m ν v + 1) * ε
  uniform_error : ∀ z ∈ Icc 0 T,
    |Modal.coeff (β - B x) (localArc β E ω σ x s z) - Modal.coeff β (ideal β E x s η z)| ≤
      (6 * (ceiling β E + 2) * tubeFactor β E H T m + 1) * ε
  unique : ∀ z ∈ Icc (τ-r) (τ+r), (localArc β E ω σ x s z).1 (markMode t) = 0 → z = d

variable {β E H T m ν v r ε l u τ d : ℝ} {ω : Mode N → ℝ} {σ : ℕ → ℝ}
    {x y : Table N w Pair} {η : ↥(activeModes s) → ℝ}

theorem Estimates.flight (he : Estimates β E H m T ν ε ω σ x s η)
    {h : Step s t} (hw : Window β E l u v r x h η τ)
    (hl : 0 ≤ l) (hu : u ≤ T) (hv : 0 < v) (hr : 0 ≤ r)
    (hclose : tubeFactor β E H T m * ε ≤ v / 2)
    (hsmall : tubeFactor β E H T m * ε < ν * (v / 2) * r) :
    ∃ d, Flight β E H T m ν v r ε l u ω σ x s t η τ d := by
  obtain ⟨hp, d, hd, hz, hv', htime, hstate, hcoeff, hall, huniq⟩ :=
    he.stop h.targetMark hv hr (hw.bounds.trans (Icc_subset_Icc hl hu))
      hclose hsmall hw.zero hw.velocity
  exact ⟨d, hw.bounds (Ioo_subset_Icc_self hd), hd, hp, hz, hv',
    htime, hstate, hcoeff, hall, huniq⟩

theorem Flight.stepControl (hf : Flight β E H T m ν v r ε l u ω σ x s t η τ d)
    (hv : 0 < v) (hc : ∃ A : Correction (Mode N),
      (∀ i : Mode N, i ∈ A.active ↔ i.val ∈ activeAt (edge s)) ∧
      A.LinearStep (markMode s) (markMode t) (x s) (localArc β E ω σ x s d) ∧
      A.Fixed (markMode s) (markMode t) (y s) (y t)) :
    StepControl β E l u ω σ x y s t d :=
  ⟨hf.duration, hf.positive, ⟨hf.zero, (half_pos hv).trans_le hf.velocity⟩, hc⟩

/-- All stopping times on the same table, for the actual short arcs.
The moving ideal times are the only input requiring continuity. -/
theorem exists_continuous_flights
    {U : Set (Table N w Pair)} {η : ∀ s : Node N w, ↥(activeModes s) → ℝ}
    {τ : Table N w Pair → Node N w → ℝ} {ε : Node N w → ℝ}
    (hl : 0 ≤ l) (hu : u ≤ T) (hv : 0 < v) (hr : 0 ≤ r)
    (hτ : ∀ s t, Step s t → ContinuousOn (fun x => τ x s) U)
    (he : ∀ x ∈ U, ∀ s, Estimates β E H m T ν (ε s) ω σ x s (η s))
    (hw : ∀ x ∈ U, ∀ s t, ∀ h : Step s t, Window β E l u v r x h (η s) (τ x s))
    (hclose : ∀ s, tubeFactor β E H T m * ε s ≤ v / 2)
    (hsmall : ∀ s, tubeFactor β E H T m * ε s < ν * (v / 2) * r) :
    ∃ time : Table N w Pair → Node N w → ℝ,
      (∀ s t, Step s t → ContinuousOn (fun x => time x s) U) ∧
      ∀ x ∈ U, ∀ s t, Step s t →
        Flight β E H T m ν v r (ε s) l u ω σ x s t (η s) (τ x s) (time x s) := by
  let Q (x : Table N w Pair) (s t : Node N w) (d : ℝ) :=
    Flight β E H T m ν v r (ε s) l u ω σ x s t (η s) (τ x s) d
  have hf (x) (hx : x ∈ U) (s t : Node N w) (h : Step s t) :
      ∃ d ∈ Icc (τ x s - r) (τ x s + r), d ∈ Icc l u ∧
        (localArc β E ω σ x s d).1 (markMode t) = 0 ∧ Q x s t d ∧
        ∀ z ∈ Icc (τ x s - r) (τ x s + r),
          (localArc β E ω σ x s z).1 (markMode t) = 0 → z = d := by
    obtain ⟨d, hd⟩ := (he x hx s).flight (hw x hx s t h) hl hu hv hr (hclose s) (hsmall s)
    exact ⟨d, Ioo_subset_Icc_self hd.window, hd.duration, hd.zero, hd, hd.unique⟩
  obtain ⟨time, ht, hs⟩ := exists_continuous_stops
    (a := fun x s => τ x s - r) (b := fun x s => τ x s + r)
    (fun s t h => (hτ s t h).sub continuousOn_const)
    (fun s t h => (hτ s t h).add continuousOn_const) Q hf
  exact ⟨time, ht, fun x hx s t h => (hs x hx s t h).2.2.2.1⟩

end TrialArc
end Kirchhoff.Cascade
