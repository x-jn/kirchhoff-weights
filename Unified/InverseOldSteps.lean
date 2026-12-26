module

public import Unified.InverseIdealClock
public import Unified.TrialPhysical
public import Unified.RestoreFinite

@[expose] public section

/-!
# Identifications on an unchanged prefix

The center value, the output of the preceding shot and the nominal
event window all use the same integer source index after extension.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Cascade.Directions (Pair)
open Weights.Inverse

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R f g α μ β E l T : ℝ} {ω δ : Label → ℝ}
    {Y : c.before.Shot a R β α μ E l T ω δ}
    {e : Fin (M+1)} {i j : c.Time e}

theorem old_values (Y : c.before.Shot a R β α μ E l T ω δ)
    (u : Forecast.Start) (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair)
    (he : e.val < M) (i : c.Time e) :
    Y.z.1 ⟨e.val,he⟩ i =
      u.centerY c (c.prefixValues (fun k s => c.before.state β Y.ε Y.z s k)) φ e i := by
  rw [u.centerY_old c _ φ he i]
  symm
  funext k
  exact (congrArg (fun s => c.before.state β Y.ε Y.z s (c.before.label ⟨e.val,he⟩ i k))
    (c.prefix_stamp ⟨e.val,he⟩ i)).trans
      (c.before.state_active β Y.ε Y.equations.agrees ⟨e.val,he⟩ i k)

theorem old_output (Y : c.before.Shot a R β α μ E l T ω δ)
    (u : Forecast.Start) (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair)
    (he : e.val < M) (hj : j.val = i.val+1) :
    u.centerY c (c.prefixValues (fun k s => c.before.state β Y.ε Y.z s k)) φ e j =
      c.activeOut Y.r e i := by
  rw [← old_values Y u φ he j,Y.equations.active ⟨e.val,he⟩ i j hj]
  funext k
  exact congrArg (fun s => Y.r.endPair s (kept p c.tag e.val (side (i.val+1)) k))
    (c.prefix_stamp ⟨e.val,he⟩ i).symm

variable {c : Clock Bool p (M+1)}
    {y₀ : Key → MarkTemplates.Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y₀ T₀}
    {b : Values p} {hf : ∀ u, (P u).b.frame = CutFrame.frame u}
    {τ τ' : ℕ → ℝ} {i j : c.Time e}

theorem Centers.prior_eq (h : c.Centers P b hf τ) (h' : c.before.Centers P b hf τ')
    (he : e.val < M) (hj : j.val = i.val+1) :
    τ' (c.stamp e i) = τ (c.stamp e i) := by
  have ht : c.stamp e i = c.before.stamp ⟨e.val,he⟩ i := c.prefix_stamp ⟨e.val,he⟩ i
  exact (congrArg τ' ht).trans ((h' ⟨e.val,he⟩ i j hj).trans (h e i j hj).symm)

end Kirchhoff.Unified.Stage.Restore.Clock
