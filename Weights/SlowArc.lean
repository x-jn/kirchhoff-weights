module

public import Weights.SlowContinuity
public import Kirchhoff.Slow.TripleMatched

@[expose] public section

/-!
# The unduplicated mode at a section hit

At zero detuning it is the original planar mode along the entire flight.
The formulas are joint in all section data, including the slow coordinates.
-/

noncomputable section

namespace Kirchhoff.Weights.WordTransfer

open Modal Hyperbolic Set Slow
open Itinerary hiding Point
open Slow.Section (Side)
open Slow.PhysicalLift (Order)
open Slow.Coordinates (Point)
open Slow.TripleFlight (initial freq)
open Certificate.Physical (modeX modeV phaseC phaseD along time domain)

def kept (σ : Order) := σ.symm 2
def original (s : Side) := PlanarArc.other (PlanarArc.index s)

/-- Fractional change from g to ag on the first switch and from af back
to f on the second. -/
def detune : Side → ℝ → ℝ
  | .low => fun ε => ε ^ 2
  | .high => fun ε => -(ε ^ 2) / (1 + ε ^ 2)

@[simp] theorem detune_zero (s : Side) : detune s 0 = 0 := by
  cases s <;> simp [detune]

theorem detune_continuous (s : Side) : Continuous (detune s) := by
  cases s <;> unfold detune <;> fun_prop (disch := intro x; positivity)

theorem freq_kept (σ : Order) (s : Side) (r ε : ℝ) :
    freq σ s r ε (kept σ) = Flight.μ s + ε ^ 2 * r := by
  simp [freq, PhysicalLift.frequencies, kept]

theorem mode_kept (σ : Order) (ε : ℝ) (z : Rotation.State) :
    mode (kept σ) (PhysicalLift.pack σ (Rotation.lift ε z)) = z.2 := by
  simp [mode, kept, PhysicalLift.pack, PhysicalLift.select, Rotation.lift]

variable (σ : Order) (s : Side) (r : ℝ) {i : Node} {a : Plane} (η : Plane)

theorem planar_flow (h : Certificate.Section.InBox i true a.1 a.2)
    {t : ℝ} (ht : t ∈ uIcc 0 (time a)) :
    flow Flight.β (freq σ s r 0) (initial σ s 0 (a,η)) t =
      PhysicalLift.pack σ (Rotation.lift 0 (PlanarArc.curve (PlanarArc.index s) a η t)) := by
  have hf := Flight.flight_zero_of_pos s r (a := a) h.x_pos (lt_trans (by norm_num) h.high_pair) η
  rw [initial, ← hf.start]
  exact (hf.solves.eqOn_flow σ ht).symm

theorem planar_data (h : Certificate.Section.InBox i true a.1 a.2)
    {t : ℝ} (ht : t ∈ uIcc 0 (time a)) :
    let q := flow Flight.β (freq σ s r 0) (initial σ s 0 (a,η)) t
    q.1 (kept σ) = modeX a (original s) t ∧ q.2 (kept σ) = modeV a (original s) t ∧
      Modal.coeff Flight.β q = along a t := by
  dsimp only
  rw [planar_flow σ s r η h ht]
  have he := mode_kept σ 0 (PlanarArc.curve (PlanarArc.index s) a η t)
  refine ⟨congrArg Prod.fst he, congrArg Prod.snd he, ?_⟩
  rw [PhysicalLift.coeff_pack, Rotation.coeff_eq, Rotation.coeff, Flight.β, PlanarArc.base_curve]
  simp [Coordinates.aux]

theorem planar_mode_ne (h : Certificate.Section.InBox i true a.1 a.2) :
    mode (kept σ) (initial σ s 0 (a,η)) ≠ 0 := by
  have he := planar_data σ s 0 η h left_mem_uIcc
  rw [flow_zero] at he
  intro hm
  apply Certificate.Physical.mode_nonzero h (original s) 0
  rw [← he.1, ← he.2.1]
  change radius (mode (kept σ) (initial σ s 0 (a, η))) = 0
  rw [hm]
  simp [radius]

def entries (σ : Order) (s : Side) (r ε : ℝ) (z : Point) : Entries :=
  arcEntries Flight.β (freq σ s r ε) (initial σ s ε z) (kept σ) (detune s ε)
    (Flight.duration s r (ε,z))

theorem entries_base (h : Certificate.Section.InBox i true a.1 a.2) :
    BaseEntries (entries σ s r 0 (a,η))
      (phaseC a (time a) (original s)) (phaseD a (time a) (original s)) := by
  have hf := Flight.flight_zero_of_pos s r (a := a) h.x_pos (lt_trans (by norm_num) h.high_pair) η
  rw [entries, detune_zero, hf.duration_eq]
  have hm := resonance (planar_mode_ne σ s η h) Flight.β (freq σ s r 0) (time a)
  rw [freq_kept, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hm
  refine Eq.mp ?_ hm
  congr 1
  · unfold phaseC Passive.C
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨hx,hv,hc⟩ := planar_data σ s r η h ht
    simp only [Passive.cDensity, hx, hv, hc]
    rfl
  · unfold phaseD Passive.D
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨hx,hv,hc⟩ := planar_data σ s r η h ht
    simp only [Passive.dDensity, hx, hv, hc]
    rfl


theorem freq_continuous : Continuous (freq σ s r) := by
  apply continuous_pi
  intro i
  unfold freq PhysicalLift.frequencies
  generalize σ i = j
  fin_cases j <;> simp <;> fun_prop

theorem continuousAt_lift {v : ℝ × Rotation.State} (hv : Coordinates.sq v.2.1.1 ≠ 0) :
    ContinuousAt (fun y : ℝ × Rotation.State => Rotation.lift y.1 y.2) v := by
  have hn : ContinuousAt (fun y : ℝ × Rotation.State => Coordinates.sq y.2.1.1) v :=
    Coordinates.contDiff_sq.continuous.continuousAt.comp continuousAt_snd.fst.fst
  unfold Rotation.lift Coordinates.chart Coordinates.mix Coordinates.aux Coordinates.perp
  fun_prop (disch := assumption)

theorem initial_continuous (h : Certificate.Section.InBox i true a.1 a.2) :
    ContinuousAt (fun y : ℝ × Point => initial σ s y.1 y.2) (0,a,η) := by
  have hx : 0 < Section.position Flight.β Flight.level a := by
    rw [Flight.β, Flight.level, Section.position_fixed]
    exact h.x_pos
  have hy : 0 < Coordinates.sq a := lt_trans (by norm_num) h.high_pair
  have hb : 0 < Flight.β := by unfold Flight.β; norm_num
  have hz := (Section.smooth_embed s (z := (a,η)) hb hx hy).continuousAt
  have hq : 0 < Coordinates.sq (Section.embed s Flight.β Flight.level (0,a,η)).1.1 := by
    rw [Section.embed_zero s (z := (a,η)) hb hx]
    exact Section.state_nonzero s (z := (a,η)) hx hy
  have hl := continuousAt_lift (v := (0, Section.embed s Flight.β Flight.level (0,a,η))) hq.ne'
  exact (PhysicalLift.packMap σ).continuous.continuousAt.comp' (hl.comp'
    (f := fun y : ℝ × Point => (y.1, Section.embed s Flight.β Flight.level y))
    (continuousAt_fst.prodMk hz))

theorem entries_continuous (h : Certificate.Section.InBox i true a.1 a.2) :
    ContinuousAt (fun y : ℝ × Point => entries σ s r y.1 y.2) (0,a,η) := by
  have ht := (Flight.duration_smooth_of_pos s r (a := a)
    h.x_pos (lt_trans (by norm_num) h.high_pair) η).continuousAt
  exact continuousAt_entry Flight.β (kept σ)
    ((freq_continuous σ s r).continuousAt.comp' continuousAt_fst)
    (initial_continuous σ s η h) ((detune_continuous s).continuousAt.comp' continuousAt_fst)
    ht (planar_mode_ne σ s η h)

end Kirchhoff.Weights.WordTransfer
