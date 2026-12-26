module

public import Unified.TrialSeed
public import Unified.ForecastCenterBounds

@[expose] public section

/-! # Splicing a finite orbit to the model at the next edge -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Weights.Inverse
open Cascade.Directions (Pair)
open Cascade.UniformInverse (first last)
open Forecast (Parameter)
open Real

variable {σ : Type} {p M W : ℕ} [NeZero p] (c : Clock σ p (M+1))
    {a R α μ A J E : ℝ} {V : ℕ → ℝ} {K : ℕ}
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)

/-- The old section coordinates are read directly from physical labels. -/
def prefixValues (X : Label → ℕ → Pair) : c.State :=
  fun e i j => X (c.label e i j) (c.stamp e i)

theorem prefix_anchor (i : c.Slot) :
    i.active (c.prefixValues X) = X (c.slotLabel i) i.inner := by
  change X (c.label i.edge i.time i.pair) _ = _
  rw [c.label_time]
  rfl

theorem internal_first (e : Fin (M+1)) :
    c.prefixValues X e (first _ _) (I (c.m.kind e)) = X (high e.val) (c.center e.val) := by
  simp only [prefixValues,label,c.side_first,c.stamp_first]
  exact congrArg (fun l => X l (c.center e.val)) (kept_internal p c.tag e.val false)

theorem internal_last (e : Fin (M+1)) :
    c.prefixValues X e (last _ _) (I (c.m.kind e)) =
      X (high (e.val+1)) (c.center (e.val+1)) := by
  simp only [prefixValues,label,c.side_last,c.stamp_last]
  exact congrArg (fun l => X l (c.center (e.val+1))) (kept_internal p c.tag e.val true)

theorem prefix_joined : Joined c.m I (c.prefixValues X) := by
  intro e f hf
  rw [c.internal_last,c.internal_first,hf]

/-- Both histories and the model losses are read at the actual
integer chosen for the new stay. -/
def forecastBox (a R α μ A J E : ℝ) (V : ℕ → ℝ) (K : ℕ) (loss : ℕ → ℝ) : c.Box :=
  c.trial a R α μ A J E V K (g.centerY c (c.prefixValues X) φ) (g.centerZ c X) (g.centerE c E loss)

open Damping.Waits (incoming cutoff)

theorem forecast_nonempty {q : Stage.Passive.Constants} {q₀ : Parameter} {D r v η : ℝ}
    (u : Stage.Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hPred : Forecast.Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r v η (Forecast.sizes α c.short))
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A)
    (hy : ∀ i : c.Slot, ‖i.active (g.centerY c (c.prefixValues X) φ)‖ ≤ q.E*i.factor α)
    (hx : ∀ i : c.Slot, ∀ j : i.Local c.N, i.index j < c.center M →
      ‖X (c.slotLabel i) (i.index j)‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (hj : JumpBound c.m (c.trialScale a R α V K)
      (modelJump c.m I (g.centerY c (c.prefixValues X) φ)) q.J)
    (E : ℝ) (loss : ℕ → ℝ) :
    (c.forecastBox g X φ a R α μ A q.J E V K loss).box.Nonempty := by
  refine c.trial_nonempty u hp hS hA hy ?_ ?_ hj (energyUpdate_zero ..)
  · exact fun i j => g.centerZ_size c X hPred hp u i j (hx i j)
  · exact fun i hi => g.center_anchor_old c X _ φ i hi (c.prefix_anchor X i)

end Kirchhoff.Unified.Stage.Restore.Clock
