module

public import Kirchhoff.Slow.NominalData
public import Kirchhoff.Slow.PlanarCut

@[expose] public section

/-!
# Planar crossings at the matched end states

Both splices come from the same four periodic solutions as the two
switches. The identity frame suffices on each planar section. The last
arrival is the initial mark on the next clock, with only the prescribed
high-mode reflection remaining.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Modal Modal.Mark Cascade Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} (D : Paired w ε)
    (M : Marks w ε D.endpoints) (he : M.e = stageSign w ε)

set_option maxRecDepth 4096

include he in
theorem planar_F : M.HasEdge 1 := by
  obtain ⟨_,hj,_⟩ := D.both_links.1
  obtain ⟨b,z,l,t,hn,hl,ht,hL,hR,hf⟩ :=
    hj.nominal_at_marks_frame (D.choices.ready 1) (stageSign_sq w ε 1)
      (M.physical_mem 1) (M.physical_mem 2) (M.stage he 1) (M.stage he 2)
  rw [planarBase_F] at hn hl ht hL hR
  refine M.hasEdge D.choices 1 b z l t hn ?_ ?_ ?_ ?_ ?_
  · rw [M.localState_left]
    exact hl.trans (Marks.pair_lift _).symm
  · rw [M.localState_right _ (by decide)]
    exact ht.trans (Marks.pair_lift _).symm
  · rw [localPeriod_left]
    exact hL
  · rw [localPeriod_right _ _ _ _ (by decide)]
    exact hR
  · exact hf.trans (ContinuousLinearEquiv.ext rfl)


include he in
theorem planar_G : M.HasEdge 3 := by
  obtain ⟨_,hj,_⟩ := D.both_links.2
  obtain ⟨_,hv⟩ := D.last_signed M he
  obtain ⟨b,z,l,t,hn,hl,ht,hL,hR,hf⟩ :=
    hj.nominal_at_marks_frame (D.choices.ready 3) (stageSign_sq w ε 3)
      (M.physical_mem 3) (M.localState_section D.choices 3 true) (M.stage he 3) hv
  rw [planarBase_G] at hn hl ht hL hR
  refine M.hasEdge D.choices 3 b z l t hn ?_ ht ?_ (hR.trans D.localPeriod_last) ?_
  · rw [M.localState_left]
    exact hl.trans (Marks.pair_lift _).symm
  · rw [localPeriod_left]
    exact hL
  · exact hf.trans (ContinuousLinearEquiv.ext rfl)

end Kirchhoff.Slow.Chain.Pattern.Paired
