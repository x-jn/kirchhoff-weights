module

public import Weights.PhaseShotsClose
public import Unified.ForecastModels

@[expose] public section

/-!
# Signed forecast at the last edge

Subtracting the last center converts the stamped local index into the
nonnegative return index in the candidate forecast.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference (MovingMarks Four)
open Kirchhoff.Weights.Phase (signedPeriod)
open Kirchhoff.Unified
open Kirchhoff.Unified.Select (connectionPeriod candidateStart)
open Kirchhoff.Unified.Forecast (Parameter Orbit State)
open Kirchhoff.Unified.Stage.Restore (Clock)

variable {p M K k : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E R : ℝ} {V : Set Key} {B : Fin 4 → Return}
    {v : Key → MarkTemplates.Pair} {d₀ : Key → ℝ}
    {n : MovingMarks β E B V v d₀} {P : CutAssembly.System a f g β E v d₀}
    {ω : Label → ℝ} {γ : ℝ → ℝ}

theorem candidate_at_last (X : Four n P)
    (A A' : Parameter → Orbit Label) (t : State Label)
    (W : Label → ℕ → Directions.Pair) (loss : ℕ → ℝ)
    (hk : c.out M = k) (i : c.Time (Fin.last M)) :
    signedPeriod X ω R γ K M k A A' t i.val =
      connectionPeriod X ω R M (Clock.forecast (c := c) β
       ((candidateStart a R β ω γ K M A A' t).samples c W E loss) (Fin.last M) i) i.val := by
  have hix : c.stamp (Fin.last M) i - c.center M = (i.val+(k:ℤ)).toNat := by
    rw [c.stamp_eq,Fin.val_last,Nat.add_sub_cancel_left]
    change (i.val+(c.out M:ℤ)).toNat = _
    rw [hk]
  rw [signedPeriod,Clock.forecast,Forecast.Start.samples,
    ite_eq_right (show ¬(Fin.last M).val < M from lt_irrefl _),hix,hk]
  rfl

end Damping.Sparse
