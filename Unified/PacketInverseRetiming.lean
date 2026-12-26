module

public import Unified.PacketInverse
public import Unified.RetimingPhase
public import Unified.RetimingBands

@[expose] public section

/-!
# Retaining the packet products under later choices of waits

On the old band all phase divisors are computed from the same
matrix table. Only the exterior product estimates need to be transported.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Passive

open Cascade Cascade.Directions Cascade.PassiveRoute Weights.Phase
open Restore.Clock (Retiming)

variable {q : Constants} {α μ θ : ℝ} {S H D : ℕ → ℝ} {e f : ℕ → ℕ}
    {K M : ℕ} {A : Label → ℕ → Op} {route : HalfStay.Route}

theorem PacketData.retime
    (u : PacketData q α μ S H e K M A D route)
    (h : PreparedBands route S H e K M A q.B q.c θ μ)
    (he : ∀ j < M, e j = f j) (hK : 2 ≤ K)
    (hr : Prepared route K) (hrate : PreparationRate route μ) (hμ : 0 ≤ μ) :
    PacketData q α μ S H f K M A D route := by
  have hk : 1 ≤ K := by omega
  have hb := Retiming.preparedBands he hk h
  constructor
  · intro i hi hl v hv hp
    have hx := u.past _ hi hl _ hv hp
    have ht : pastStop S H e i = pastStop S H f i := middle_agree he hi.le
    have hj : 4*(i.1-K) ≤ introEdge i :=
      (middle_strict S H e).le_iff_le.mp (past_order S H e hk i)
    have hs : pastStart S H e K i = pastStart S H f K i :=
      middle_agree he (hj.trans hi.le)
    rw [ht,hs] at hx
    exact (hb.past_data hr hK hl hi.le hrate hμ hv hp hx.det hx.dur hx.far).1
  · intro i hi hl v hv hp
    have hx := u.future _ hi hl _ hv hp
    have hs : futureStart S H e i = futureStart S H f i := middle_agree he hl
    have ht : futureStop S H e K M i = futureStop S H f K M i :=
      middle_agree he (show endMark K M i ≤ M from min_le_right ..)
    rw [hs,ht,middle_agree he (le_refl M)] at hx
    exact hb.future_data hr hl hv hp hx.det hx.dur hx.far

end Kirchhoff.Unified.Stage.Passive
