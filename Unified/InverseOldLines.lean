module

public import Unified.InverseOldSteps
public import Unified.InverseClocks
public import Unified.InverseReference
public import Unified.BootstrapPhysical
public import Unified.BootstrapModel
public import Unified.StageMeasurements
public import Unified.RestoreBands

@[expose] public section

/-!
# Active end conditions from the preceding physical solution

The required transfer estimate is tested on all lines retained
from the previous solution. This includes recent labels, since the
predecessor of the slot belongs to the actual preceding support.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Cascade.Trial.Active (Periods)
open Cascade.MarkedFrames (Block)
open Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Weights.CutReference Weights.Phase Bootstrap
open Damping.Transfer.Modal (Trace)

variable {σ : Type} {p M K W n : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {q : Passive.Constants} {ω δ : Label → ℝ} {V : ℕ → ℝ} {a R α μ β E l T : ℝ}
    {e : ℕ → ℕ} {F G : Trace Label} {A U : Label → ℕ → Op}
    {z : HalfStay.Route} {g : Forecast.Start} {κ : Loss.Compact} {j : Loss.Input}

theorem Measurements.all_old_arcs
    (h : c.Measurements g κ j a R α μ V K n F G)
    (u : Passive.PreparedTrial q a R α μ V c.short c.long e K W (M+1) F A z)
    (he : c.out = Weights.Phase.outgoing c.short c.long e)
    (w : Passive.PreparedTrial q a R α μ V c.short c.long e K W M G U z)
    (hβ : 0 ≤ F.base) (hL : u.B ≤ j.L)
    (b : c.Slot) (hb : b.markIndex < M) :
    c.OldArcs a R α j.L j.J (κ.radius a μ) V K F G A U b := by
  have hi : introEdge (c.slotLabel b) < M := mem_support.mp
    (c.previous.slotLabel_mem (b.predecessor hb))
  intro s hs
  obtain ⟨x,hx,ht,_,hd,hr⟩ := h.earlier s hs
  exact hx.old_step u w he hi (u.test_label (hi.trans (Nat.lt_succ_self M)) hβ hL) ht hd hr

theorem prefix_readings (Y : c.before.Shot a R β α μ E l T ω δ)
    (u : Forecast.Start) (φ : ∀ e : Fin (M+1), ℤ → Forecast.Parameter → c.Axis e → Directions.Pair) :
    (fun e : Fin M =>
      u.centerY c (c.prefixValues (fun k s => c.before.state β Y.ε Y.z s k)) φ e.castSucc)
      = Y.z.1 := by
  funext e i
  exact (old_values (c := c) (e := e.castSucc) Y u φ e.isLt i).symm

variable {c : Clock Bool p (M+1)}
    {f g₀ : ℝ} {V₀ : Set Key} {B : Fin 4 → Return} {y₀ : Key → MarkTemplates.Pair} {T₀ : Key → ℝ}
    {m : MovingMarks β E B V₀ y₀ T₀} {P : CutAssembly.System a f g₀ β E y₀ T₀}
    {X : Four m P} {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {F₀ G₀ : Periods (S (p := p) (σ := Bool))}
    {Y : c.before.Shot a R β α μ E l T ω δ}
    {Z : c.State} {X₁ : Parameters c.m (Forecast.State Label)}

theorem aligned_of_previous
    (hl : OnLines c.before.m I F₀ G₀ (c.before.bandsAt a R β ω δ e K Y.r)
      (Bootstrap.target c.before β Y.ε Y.z (signedTable c.before.m b X hf)) Y.z.1)
    (hz : (fun e : Fin M => Z e.castSucc) = Y.z.1)
    (hp : ∀ e : Fin M, ∀ i : c.before.Time e, forecast (c := c) β X₁ e.castSucc i =
      c.before.parameters β Y.ε Y.z e i)
    (hn : Z (Fin.last M) =
      evaluate (signedTable c.m b X hf) (forecast (c := c) β X₁) (Fin.last M)) :
    Aligned c.m I F₀ G₀ (evaluate (signedTable c.m b X hf) (forecast (c := c) β X₁)) Z := by
  let Z₀ := evaluate (signedTable c.m b X hf) (forecast (c := c) β X₁)
  have hp' : (fun e : Fin M => Z₀ e.castSucc) =
      Bootstrap.target c.before β Y.ε Y.z (signedTable c.before.m b X hf) := by
    funext e i
    exact congrArg (signedTable c.m b X hf e.castSucc i) (hp e i)
  rw [← hz,← hp'] at hl
  exact prefix_aligned (kind := c.m.kind) (S₀ := c.short) (H₀ := c.long) (p := c.out)
    (Z := Z₀) (Y := Z) hl hn

theorem aligned_empty {c : Clock Bool p (0+1)}
    {Y Z : c.State} (hn : Y (Fin.last 0) = Z (Fin.last 0)) :
    Aligned c.m I F₀ G₀ Z Y := by
  have he : Y = Z := by
    funext e
    have : e = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e.isLt))
    rw [this]
    exact hn
  subst Y
  constructor <;> intro e _ <;> simp

end Kirchhoff.Unified.Stage.Restore.Clock
