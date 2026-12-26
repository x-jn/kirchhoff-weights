module

public import Damping.ChainContinuous
public import Damping.ChainInput
public import Kirchhoff.Slow.PhysicalError
public import Kirchhoff.Slow.TriplePaired

@[expose] public section

/-!
# The unchanged pair in the lifted flight

In the unpermuted triple the two split modes have indices zero and one.
Index two is the unchanged pair. It represents G on the first switch
and F' at the issuer of the second.
-/

noncomputable section
namespace Damping.Chain

open Kirchhoff Kirchhoff.Modal Kirchhoff.Slow Kirchhoff.Cascade
open Kirchhoff.Certificate.Symbolic (Plane)
open Kirchhoff.Itinerary (Node)
open Kirchhoff.Slow.Chain (offset)
open Kirchhoff.Slow.ArcWord (side)
open scoped Topology

set_option maxRecDepth 4096

abbrev Raw := Coordinates.Point
abbrev Params := ℝ × Raw
def other (j : Letter) : Fin 2 := PlanarArc.other (PlanarArc.index (side j))
def freqs (j : Letter) (ε : ℝ) := TripleFlight.freq 1 (side j) (offset j) ε
def source (j : Letter) (p : Params) := TripleFlight.initial 1 (side j) p.1 p.2
def duration (j : Letter) (p : Params) := Flight.duration (side j) (offset j) p
def detuning (j : Letter) (ε : ℝ) : ℝ :=
  match j with
  | .F => ε^2
  | .G => 1 / (1+ε^2) - 1

def row (j : Letter) (p : Params) : Packet :=
  arc Flight.β (freqs j p.1) (source j p) 2 (detuning j p.1) (duration j p)

@[simp] theorem detuning_zero (j : Letter) : detuning j 0 = 0 := by
  cases j <;> simp [detuning]

theorem detuning_pos {ε : ℝ} (he : ε ≠ 0) : 0 < detuning .F ε :=
  sq_pos_of_ne_zero he

theorem detuning_neg {ε : ℝ} (he : ε ≠ 0) : detuning .G ε < 0 := by
  rw [detuning,sub_neg]
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1 + ε^2)).mpr
  linarith [sq_pos_of_ne_zero he]

theorem continuous_detuning (j : Letter) : Continuous (detuning j) := by
  cases j
  · exact continuous_id.pow 2
  · have hc : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
    exact (hc.div (hc.add (continuous_id.pow 2))
      (fun ε : ℝ => by dsimp; positivity)).sub hc

theorem frequency_zero (j : Letter) : freqs j 0 2 = Certificate.Physical.frequencies (other j) := by
  change Flight.μ (side j) + 0^2 * _ = _
  simp [Flight.μ, other]

theorem first_frequency (ε : ℝ) :
    (1 + detuning .F ε) * freqs .F ε 2 = (1+ε^2)*(18/5) := by
  change (1+ε^2) * (18/5+ε^2*0) = _
  ring

theorem second_frequency (ε : ℝ) :
    (1 + detuning .G ε) * freqs .G ε 2 = 1 := by
  change (1+(1/(1+ε^2)-1))*(1+ε^2*1) = 1
  rw [show 1 + (1/(1+ε^2)-1) = 1/(1+ε^2) by ring, mul_one,
    div_mul_cancel₀ _ (by positivity)]

theorem continuous_freqs (j : Letter) : Continuous (freqs j) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact (continuous_const.add (continuous_id.pow 2)).mul continuous_const
  · exact continuous_const.add ((continuous_id.pow 2).mul continuous_const)

variable {i : Node} {z : Plane}

theorem nominal_trajectory (j : Letter) (hz : Certificate.Section.InBox i true z.1 z.2)
    (η : Plane) {t : ℝ} (ht : t ∈ Set.uIcc 0 (Certificate.Physical.time z)) :
    flow Flight.β (freqs j 0) (source j (0,z,η)) t =
      PhysicalLift.pack 1 (Rotation.lift 0 (PlanarArc.curve (PlanarArc.index (side j)) z η t)) := by
  have hf := Flight.flight_zero_of_pos (side j) (offset j) (a := z) hz.x_pos
    (lt_trans (by norm_num) hz.high_pair) η
  have he := hf.solves.eqOn_flow 1 ht
  dsimp only at he
  rw [hf.start] at he
  exact he.symm

theorem nominal_active (j : Letter) (hz : Certificate.Section.InBox i true z.1 z.2)
    (η : Plane) {t : ℝ} (ht : t ∈ Set.uIcc 0 (Certificate.Physical.time z)) :
    active Flight.β (freqs j 0) (source j (0,z,η)) 2 t =
      (Certificate.Physical.modeX z (other j) t, Certificate.Physical.modeV z (other j) t) := by
  rw [active, nominal_trajectory j hz η ht]
  rfl

theorem nominal_coefficient (j : Letter) (hz : Certificate.Section.InBox i true z.1 z.2)
    (η : Plane) {t : ℝ} (ht : t ∈ Set.uIcc 0 (Certificate.Physical.time z)) :
    coefficient Flight.β (freqs j 0) (source j (0,z,η)) t =
      Certificate.Physical.along z t := by
  rw [coefficient, nominal_trajectory j hz η ht, PhysicalLift.coeff_pack, Rotation.coeff_eq,
    Rotation.coeff, PlanarArc.base_curve]
  simp [Coordinates.aux]

theorem nominal_entry (j : Letter) (hz : Certificate.Section.InBox i true z.1 z.2)
    (η : Plane) : rad (entry (source j (0,z,η)) 2) ≠ 0 := by
  have he := nominal_active j hz η Set.left_mem_uIcc
  rw [active_zero] at he
  rw [he]
  exact Certificate.Physical.mode_nonzero (z := z) hz (other j) 0

theorem row_nominal (j : Letter) (hz : Certificate.Section.InBox i true z.1 z.2)
    (η : Plane) : Packet.nominal (rowC (other j) z) (rowD (other j) z) (row j (0,z,η)) := by
  have ht : duration j (0,z,η) = Certificate.Physical.time z :=
    (Flight.flight_zero_of_pos (side j) (offset j) (a := z) hz.x_pos
      (lt_trans (by norm_num) hz.high_pair) η).duration_eq
  have hc : shear Flight.β (freqs j 0) (source j (0,z,η)) 2 (Certificate.Physical.time z) =
      rowC (other j) z := by
    unfold shear rowC Certificate.Physical.phaseC Passive.C
    apply intervalIntegral.integral_congr
    intro t h
    simp only [Passive.cDensity, nominal_active j hz η h, nominal_coefficient j hz η h,
      frequency_zero]
  have hd : action Flight.β (freqs j 0) (source j (0,z,η)) 2 (Certificate.Physical.time z) =
      rowD (other j) z := by
    unfold action rowD Certificate.Physical.phaseD Passive.D
    apply intervalIntegral.integral_congr
    intro t h
    simp only [Passive.dDensity, nominal_active j hz η h, nominal_coefficient j hz η h,
      frequency_zero]
  simp only [row, ht, detuning_zero]
  rw [← hc, ← hd]
  exact arc_nominal _ _ (nominal_entry j hz η) _

end Damping.Chain
