module

public import Weights.CutMovingFamily
public import Weights.CutParameters
public import Weights.OldBridge
public import Weights.OldModel

@[expose] public section

/-!
# Supported and active periods at a moving mark

The embedding and the two signs leave the coefficient unchanged.
Only the clock changes at the last transition of a generation.
-/

noncomputable section
namespace Kirchhoff.Weights.Coupled

open Cascade Cascade.MarkTemplates Modal Modal.Mark
open CutReference (MovingMarks normalized nominalRates)

variable {a f g β E : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {y : Key → MarkTemplates.Pair} {T : Key → ℝ}
    (m : MovingMarks β E B V y T) (P : CutAssembly.System a f g β E y T)

def markedPeriod (k : Key) (p : Settings (Fin 2)) : Old.Period :=
  Old.modalPeriod p.1.1 p.2 (m.state k p) (m.period k p)

def nativePeriod (r : Fin 4) (d : Bool) (p : MovingMarks.Base r) : Old.Period :=
  let h := nominalRates a f g r
  Old.modalPeriod p.1.1 p.2 (m.pointAt a r (CutAssembly.pair r) (P r).v d h p)
    (m.timeAt a r (CutAssembly.pair r) d h p)

theorem nativePeriod_read (ha : 0 < a) (r : Fin 4) (d : Bool) (p : MovingMarks.Base r) :
    let k := CutReference.anchor a r (CutAssembly.pair r) d (nominalRates a f g r)
    let q := normalized a r (CutAssembly.pair r) d p
    nativePeriod m P r d p = (markedPeriod m k q).readAt (a ^ offset d r) := by
  intro k q
  let A := a ^ offset d r
  have hA : 0 < A := pow_pos ha _
  have hh (i) : p.2 (CutAssembly.pair r d i) = (A • q.2) i := by
    change _ = A * (normalized a r (CutAssembly.pair r) d p).2 i
    rw [CutReference.normalized_freq]
    exact (mul_inv_cancel_left₀ hA.ne' _).symm
  have he := (P r).signs d
  have hc : Hill.profile p.1.1 p.2 (m.pointAt a r (CutAssembly.pair r) (P r).v d
      (nominalRates a f g r) p) =
      fun t => Hill.profile p.1.1 q.2 (m.state k q) (A*t) := by
    funext t
    rw [MovingMarks.pointAt,Hill.profile,Hill.profile,
      flow_lift (CutAssembly.pair r d) hh,coeff_liftState,flow_reflect he,coeff_reflect he,
      flow_dilate]
  dsimp only [nativePeriod,markedPeriod,Old.modalPeriod]
  rw [hc,Old.Period.readAt_physical _ _ hA]
  rfl

variable {m P} {r : Fin 4} {p : MovingMarks.Base r}

theorem nativePeriod_fixed (hc : m.Identified (P r) (nominalRates a f g r) p) :
    let h := nominalRates a f g r
    let s := (p,m.left (P r) h p)
    let t := (p,m.right (P r) h p)
    let b := (P r).b
    Old.modalPeriod p.1.1 p.2 (start s) (b.time 0 s) = nativePeriod m P r false p ∧
    Old.modalPeriod p.1.1 p.2 (start (b.target t)) (b.time 2 t) = nativePeriod m P r true p := by
  obtain ⟨hs,ht,hS,hT⟩ := hc
  dsimp only
  rw [hs,ht,hS,hT]
  exact ⟨rfl,rfl⟩

end Kirchhoff.Weights.Coupled
