module

public import Kirchhoff.Dynamics.Lift
public import Kirchhoff.Dynamics.Nearby

@[expose] public section

/-!
# Common dilation of the two planar frequencies

Changing both frequencies by the same positive factor rescales the first
flight time and leaves the signed section map, and hence its derivative,
unchanged on the positive branch of the section.
-/

noncomputable section

open Filter
open scoped Topology

namespace Kirchhoff.Nearby

open Certificate Itinerary

variable {h : Freq} {a : ℝ} {z : Point}

theorem G_dilate (a : ℝ) (h : Freq) (z : Point) (t : ℝ) :
    G ((a • h, z), t) = G ((h, z), a * t) :=
  Modal.flow_dilate _ _ _ _ _

theorem time_dilate (hh : 0 < h 0) (ha : 0 < a) (hz : 0 < Section.x z.1 z.2) :
    time (a • h) z = time h z / a := by
  obtain ⟨ht, hp, _, hn⟩ := time_spec_of_pos hh hz
  refine Event.firstTime_eq (p := p) (z := (a • h, z)) (div_pos ht ha) ?_ ?_
  · rw [p, G_dilate, mul_div_cancel₀ _ ha.ne']
    exact hp
  · rintro t ⟨h₀, h₁⟩
    rw [p, G_dilate]
    exact (hn (a * t) ⟨mul_pos ha h₀, by rwa [mul_comm, ← lt_div_iff₀ ha]⟩).ne

theorem G_time_dilate (hh : 0 < h 0) (ha : 0 < a) (hz : 0 < Section.x z.1 z.2) :
    G ((a • h, z), time (a • h) z) = G ((h, z), time h z) := by
  rw [G_dilate, time_dilate hh ha hz, mul_div_cancel₀ _ ha.ne']

theorem returnMap_dilate (hh : 0 < h 0) (ha : 0 < a) (hz : 0 < Section.x z.1 z.2)
    (i : Node) : returnMap (a • h) i z = returnMap h i z := by
  let f (w : Modal.State (Fin 2)) := Event.highSign i.val • (w.1 1, w.2 1)
  exact congrArg f (G_time_dilate hh ha hz)

theorem returnMap_dilate_eventuallyEq (hh : 0 < h 0) (ha : 0 < a)
    (hz : 0 < Section.x z.1 z.2) (i : Node) :
    returnMap (a • h) i =ᶠ[𝓝 z] returnMap h i := by
  have hc : Continuous (fun w : Point => Section.c w.2) :=
    (continuous_const.sub (continuous_const.mul (continuous_snd.pow 2))).sqrt
  have hx : Continuous (fun w : Point => Section.x w.1 w.2) :=
    ((hc.sub continuous_const).sub (continuous_fst.pow 2)).sqrt
  filter_upwards [hx.continuousAt.tendsto.eventually_const_lt hz] with w hw
  exact returnMap_dilate hh ha hw i

theorem fderiv_returnMap_dilate (hh : 0 < h 0) (ha : 0 < a) (hz : 0 < Section.x z.1 z.2)
    (i : Node) : fderiv ℝ (returnMap (a • h) i) z = fderiv ℝ (returnMap h i) z :=
  (returnMap_dilate_eventuallyEq hh ha hz i).fderiv_eq

end Kirchhoff.Nearby
