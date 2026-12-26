module

public import Kirchhoff.Slow.PassageSigns

@[expose] public section

/-!
# Alignment of the last planar return

At the first issuer the one-hit word changes both signs. Consequently
a simultaneous negation of the two modal pairs is realized by translation
through one elementary flight. The time dilation of the final support
then permits the low sign to be fixed by a choice of phase.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Itinerary Cascade Certificate

variable {w : Symbolic.AllRows} {ε : ℝ} (D : Paired w ε)

theorem first_signs : Physical.signs (left .F 0) = (![-1, -1] : Fin 2 → ℝ) := by
  have h := labels_start (fun _ => low .F) 0
  rw [start_zero] at h
  have hh : (left .F 0).val < 90 := by unfold left; omega
  funext i
  fin_cases i
  · rfl
  · exact Event.highSign_before hh

/-- The issuer at the first replacement returns with both signs negative. -/
theorem issuer_antiperiod :
    let a := D.point .F .issuer 0
    Modal.flow Flight.β (freq ε 0) (Physical.initial a) (Nearby.time (freq ε 0) a) =
      Modal.reflectPairs (![-1, -1] : Fin 2 → ℝ) (Physical.initial a) := by
  let H := D.issuer_orbit .F
  have hp : D.point .F .issuer (0 + 1) = D.point .F .issuer 0 :=
    (D.issuer_shadow .F).periodic 0
  have he := Nearby.path_time (h := before (dilation ε) .F)
    (show 0 < before (dilation ε) .F 0 from zero_lt_one) (H.inBox 0)
  rw [← H.2, hp, first_signs] at he
  exact he

theorem issuer_translate (t : ℝ) :
    let a := D.point .F .issuer 0
    FlightTails.path (freq ε 0) a (t + Nearby.time (freq ε 0) a) =
      Modal.reflectPairs (![-1, -1] : Fin 2 → ℝ) (FlightTails.path (freq ε 0) a t) := by
  have hs : ∀ i, (![-1, -1] : Fin 2 → ℝ) i ^ 2 = 1 := by
    intro i
    fin_cases i <;> norm_num
  exact Modal.signed_translate hs D.issuer_antiperiod t

theorem final_time (t : ℝ) :
    let a := D.point .F .issuer 0
    FlightTails.path (freq ε 3) a (t / dilation ε) =
      FlightTails.path (freq ε 0) a t := by
  intro a
  change Modal.flow Flight.β (dilation ε • freq ε 0) (Physical.initial a) _ =
    Modal.flow Flight.β (freq ε 0) (Physical.initial a) _
  rw [Modal.flow_dilate, mul_div_cancel₀ _ (zero_lt_one.trans D.choices.grows).ne']

/-- A single time shift works on the entire last periodic orbit. -/
theorem final_shift :
    ∃ T : ℝ, ∀ t : ℝ,
      Modal.reflectPairs (finalReflection w ε)
        (FlightTails.path (freq ε 0) (D.point .F .issuer 0) t) =
      Modal.reflectPairs (stageSign w ε 3)
        (FlightTails.path (freq ε 3) (D.point .F .issuer 0) ((t+T) / dilation ε)) := by
  rcases sq_eq_one_iff.mp (stageSign_sq w ε 3 0) with h | h
  · have he : finalReflection w ε = stageSign w ε 3 := by
      funext i
      fin_cases i <;> simp [finalReflection, h]
    refine ⟨0, fun t => ?_⟩
    rw [he, add_zero, D.final_time]
  · have he : finalReflection w ε = stageSign w ε 3 * ![-1, -1] := by
      funext i
      fin_cases i <;> simp [finalReflection, h]
    refine ⟨Nearby.time (freq ε 0) (D.point .F .issuer 0), fun t => ?_⟩
    rw [D.final_time, D.issuer_translate, he, Modal.reflect_mul]

theorem align_final (t : ℝ) :
    ∃ s : ℝ, Modal.reflectPairs (finalReflection w ε)
        (FlightTails.path (freq ε 0) (D.point .F .issuer 0) t) =
      Modal.reflectPairs (stageSign w ε 3)
        (FlightTails.path (freq ε 3) (D.point .F .issuer 0) s) := by
  obtain ⟨T, hT⟩ := D.final_shift
  exact ⟨(t+T) / dilation ε, hT t⟩

end Kirchhoff.Slow.Chain.Pattern.Paired
