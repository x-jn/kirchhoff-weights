module

public import Unified.TrialAssembly
public import Unified.ForecastModels

@[expose] public section

/-! # Feasibility and matching of the common trial box -/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Weights.Inverse Bootstrap
open Cascade.Directions (Pair)
open Forecast (Parameter)
open Cascade.UniformInverse (first last)
open Damping.Waits (incoming cutoff)
open Real

variable {σ : Type} {p M W K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α μ β L D A E B C H : ℝ} {V : ℕ → ℝ} {b : c.Box}

theorem Initial.nonempty (h : c.Initial a B b)
    (hC : 0 < C) (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hJ : b.radius = activeRadius C H B) :
    b.box.Nonempty := by
  have hle : B ≤ b.radius := by
    rw [hJ,activeRadius]
    exact le_add_of_nonneg_left (mul_nonneg hC.le (budget_pos hH hB).le)
  refine b.nonempty h.calendar (hB.trans hle)
    (SwitchBox.jump_increase (b := b) h.jump hle h.calendar)
    h.passive h.shift ?_ h.first h.energy
  intro i
  rw [h.anchored.seed_eq]
  exact h.inner i

theorem Initial.matches (h : c.Initial a B b) (t : b.box) : c.Matches t.val :=
  c.matches_box h.anchored t

/-- Finite inputs shared by all trials. The model has different
passive readings at the common middle, while the energy is shared. -/
structure BoxModel (c : Clock σ p (M+1))
    (a R α β B D : ℝ) (V : ℕ → ℝ) (K : ℕ)
    (b : c.Box) (X : Parameters c.m (Forecast.State Label))
    (P : Reference c.m S Parameter) (Q : Set Parameter) : Prop where
  start : c.Initial a B b
  readings : Models (c := c) b X α K
  earlier : Prefix (kind := c.kindAt) (S₀ := c.short) (H₀ := c.long) (p := c.out)
    I a R α D V b.Y₀ P (forecast (c := c) β X)
  inside : ∀ e i, forecast (c := c) β X e i ∈ Q

variable {q : Passive.Constants} {Q : Set Parameter}
    (g : Forecast.Start) (X : Label → ℕ → Pair)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    (oldQ : Parameters c.before.m Parameter)
    {loss : ℕ → ℝ}

/-- All the inequalities on the active and passive centers follow
from the estimates on the prefix and the common prediction. -/
theorem forecast_base {q₀ : Parameter} {r v η F : ℝ}
    (h : c.follows X φ oldQ a R α D V)
    (hs : Bootstrap.Scale a R α μ L 1 D V c.short c.long)
    (u : Stage.Passive.Uniform q a R α μ V c.short c.long K W)
    (hp : Allowed c.short c.long W c.out)
    (hPred : Forecast.Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ F r v η (Forecast.sizes α c.short))
    (hS : ∀ j, c.short (j+1) ≤ 2*c.short j)
    (hA : 0 ≤ A) (hB : D+1 ≤ B)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hr : Regular (c.refValues φ) I α L Q)
    (hm : CommonMark (c.refValues φ) I μ L Q)
    (he : ExternalSize (c.refValues φ) I α (q.E-1) Q)
    (hq : ∀ e i, c.spliceParam g oldQ e i ∈ Q)
    (hchange : ∀ e : Fin (M+1), M = e.val+1 →
      dist (c.spliceParam g oldQ (Fin.last M) (first _ _))
        (c.spliceParam g oldQ e (last _ _)) ≤ allowance L 1 * delta α c.short K M)
    (hx : ∀ i : c.Slot, ∀ j : i.Local c.N, i.index j < c.center M →
      ‖X (c.slotLabel i) (i.index j)‖ ≤ cutoff α c.short (c.slotLabel i).1)
    (hmodel : Models (c := c) (c.forecastBox g X φ a R α μ A q.J E V K loss)
      (g.samples c X E loss) α K)
    (hparam : forecast (c := c) β (g.samples c X E loss) = c.spliceParam g oldQ) :
    c.BoxModel a R α β B D V K (c.forecastBox g X φ a R α μ A q.J E V K loss)
      (g.samples c X E loss) (c.refValues φ) Q := by
  refine ⟨c.initial_forecast g X φ oldQ h hs u hp hPred hS hA hB hD hL hr hm he hq
      hchange hx E loss,hmodel,?_,?_⟩
  · rw [hparam]
    exact c.forecast_prefix g X φ oldQ h
  · rw [hparam]
    exact hq

end Kirchhoff.Unified.Stage.Restore.Clock
