module

public import Unified.ForecastActual
public import Unified.InverseIdealClock
public import Damping.TransferTimer

@[expose] public section

/-!
# The center of the return window on each signed edge

The nominal signed time is exactly the duration of the corresponding
unsigned cut visit. The rescaled moving return is exactly the native
period in the same edge clock. Both identities keep the correct
generation even at a change of scale.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Native

open Cascade Cascade.Factors
open Cascade.MarkTemplates (Key Return)
open Weights.CutReference (Four MovingMarks Room rates)
open Weights.Old (visitPeriod inputs)
open Weights.Coupled (nativePeriod)
open Stage.Restore (Clock side)
open Select (physicalRates actualQuad)
open Metric Set

variable {p M : ℕ} [NeZero p] {a f g β E R ρ L μ D : ℝ}
    {B : Fin 4 → Return} {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    {m : MovingMarks β E B V y T} {P : CutAssembly.System a f g β E y T}
    {X : Four m P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {ω : Label → ℝ} {q : Parameter} {τ : ℕ → ℝ}

def nominalInput (a f g β E : ℝ) (b : Values p) (M : ℕ) :
    MovingMarks.Base (Fin.ofNat 4 M) :=
  ((β,E),rates a f g (Fin.ofNat 4 M) (Profile.factors b (M/4)))

theorem nominal_timer {c : Clock Bool p M} (hr : Room X ρ L) (ha : 0 < a)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 ρ)
    (hτ : c.Centers P b hf τ) (e : Fin M) (i : c.Time e)
    (hs : c.stamp e i < c.center (e.val+1)) :
    τ (c.stamp e i) = (visitPeriod X (Fin.ofNat 4 e.val)
      (nominalInput a f g β E b e.val) i.val).duration := by
  have hu := hs
  rw [c.stamp_eq,c.center_succ] at hu
  have hl := i.property.1
  let j : c.Time e := ⟨i.val+1,by omega,by omega⟩
  have hj : j.val = i.val + 1 := rfl
  rw [hτ e i j hj,← Damping.Transfer.Modal.timer_at c hf hr ha hz e hj,
    Damping.Transfer.Modal.timer,Damping.Transfer.Modal.calendar_at c hf X b e hj]
  unfold Damping.Transfer.Modal.rowAt
  dsimp only
  rw [Damping.Transfer.Modal.fromCut_duration,EdgeTypes.phase_index]
  rfl

theorem physical_duration (m : MovingMarks β E B V y T)
    (P : CutAssembly.System a f g β E y T) (ha : 0 < a) (hf : 0 < f)
    (hfg : f < g) (hR : 0 < R) (ω : Label → ℝ) (M : ℕ) (d : Bool) (q : Parameter) :
    let n := M+d.toNat
    m.period (vertex a f g (Fin.ofNat 4 n)) (q,pairRates ω R a n) / speed a M n =
      (nativePeriod m P (Fin.ofNat 4 M) d (q,physicalRates ω R a M)).duration :=
  congrArg Weights.Old.Period.duration (physical_period m P ha hf hfg hR ω M d q)

end Kirchhoff.Unified.Forecast.Native
