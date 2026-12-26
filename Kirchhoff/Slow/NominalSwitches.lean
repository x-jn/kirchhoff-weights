module

public import Kirchhoff.Slow.NominalData
public import Kirchhoff.Slow.TripleMarks
public import Kirchhoff.Slow.SwitchBase

@[expose] public section

/-!
# The two switching edges at the common marked vertices

The signs transported by each three-mode passage are incorporated in
the initial choice of the periodic marks. Thus the two sections of each
cut coincide with the specified marked pair embedded in the triple.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern.Paired

open Modal Modal.Mark Cascade Certificate.Symbolic

variable {w : AllRows} {ε : ℝ} (D : Paired w ε)
    (M : Marks w ε D.endpoints) (he : M.e = stageSign w ε)

set_option maxRecDepth 4096

include he in
theorem switch_F : M.HasEdge 0 := by
  have hv := M.stage he 1
  rw [← stageSign_F] at hv
  obtain ⟨b,z,l,t,hn,hl,ht,hL,hR,hf⟩ :=
    D.grid_at_marks .F (stageSign w ε 0) (stageSign_sq w ε 0)
      (M.phaseTime 0) (M.phaseTime 1) (M.stage he 0) (M.physical_mem 0) hv (M.physical_mem 1)
  rw [switchBase_F] at hn hl ht hL hR
  refine M.hasEdge D.choices 0 b z l t hn ?_ ?_ ?_ ?_ hf
  · rw [M.localState_left]
    exact hl.trans (congrArg (fun a => liftState a (M.physical 0)) (support_F false))
  · rw [M.localState_right _ (by decide)]
    exact ht.trans (congrArg (fun a => liftState a (M.physical 1)) (support_F true))
  · rw [localPeriod_left]
    exact hL
  · rw [localPeriod_right _ _ _ _ (by decide)]
    exact hR

include he in
theorem switch_G : M.HasEdge 2 := by
  have hv := M.stage he 3
  rw [← stageSign_G] at hv
  obtain ⟨b,z,l,t,hn,hl,ht,hL,hR,hf⟩ :=
    D.grid_at_marks .G (stageSign w ε 2) (stageSign_sq w ε 2)
      (M.phaseTime 2) (M.phaseTime 3) (M.stage he 2) (M.physical_mem 2) hv (M.physical_mem 3)
  rw [switchBase_G] at hn hl ht hL hR
  refine M.hasEdge D.choices 2 b z l t hn ?_ ?_ ?_ ?_ hf
  · rw [M.localState_left]
    exact hl.trans (congrArg (fun a => liftState a (M.physical 2)) (support_G false))
  · rw [M.localState_right _ (by decide)]
    exact ht.trans (congrArg (fun a => liftState a (M.physical 3)) (support_G true))
  · rw [localPeriod_left]
    exact hL
  · rw [localPeriod_right _ _ _ _ (by decide)]
    exact hR

end Kirchhoff.Slow.Chain.Pattern.Paired
