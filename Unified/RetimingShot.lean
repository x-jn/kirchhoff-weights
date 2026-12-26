module

public import Unified.RetimingDynamics
public import Unified.ForecastRestored
public import Unified.BootstrapWindow

@[expose] public section

/-!
# Invariant projections of a solved finite shot

The terminal reading, all physical states through the last date and
every measured loss are preserved.  For active states and parameters
we prove heterogeneous equality as well as pointwise equality at each
edge, signed integer time and active coordinate.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.Retiming

open Cascade Cascade.EdgeTypes
open Cascade.Directions (Pair)
open Weights.Inverse (Times)

variable {σ : Type} {p M : ℕ} {c c' : Clock σ p M} (h : Retiming c c')
    {a R β α μ E d T A : ℝ} {ω δ : Label → ℝ}
    {s : ℕ} {U : ℕ → ℝ}

include h

theorem radius (a R : ℝ) (U : ℕ → ℝ) (hs : s ≤ c.N) :
    Stage.radius a R U c'.short c'.long c'.out s =
      Stage.radius a R U c.short c.long c.out s := by
  rw [Stage.radius, Stage.radius, h.generation hs]

theorem controls {r : Run} (hc : c.Controls a R β A U ω δ r) :
    c'.Controls a R β A U ω δ r := by
  intro s hs
  rw [h.N] at hs
  simp only [h.unit a R hs.le, h.radius a R U hs.le, h.drag a R δ hs.le, h.owner hs]
  exact hc s hs

variable [NeZero p] (y : c.Shot a R β α μ E d T ω δ)

theorem shot_r : (h.shot y).r = y.r := rfl

theorem shot_ε : (h.shot y).ε = y.ε := rfl

theorem shot_path : (h.shot y).z = h.path y.z := rfl

theorem shot_active : HEq (h.shot y).z.1 y.z.1 := h.active y.z

theorem shot_active_at (e : Fin M) (i : c.Time e) (j : c.Axis e) :
    (h.shot y).z.1 e (h.time e i) j = y.z.1 e i j := h.active_at y.z e i j

theorem shot_activeOut : HEq (c'.activeOut (h.shot y).r) (c.activeOut y.r) := h.activeOut y.r

theorem shot_energyAt (s : ℕ) : c'.energyAt (h.shot y).z s = c.energyAt y.z s :=
  h.energyAt y.z s

theorem shot_margin (hs : s ≤ c.N) :
    c'.margin β (h.shot y).z s = c.margin β y.z s :=
  h.margin y.equations.agrees hs

theorem shot_state (hs : s ≤ c.N) :
    c'.state β (h.shot y).ε (h.shot y).z s = c.state β y.ε y.z s :=
  h.state y.equations.agrees y.ε hs

theorem shot_terminal :
    Forecast.terminal c' β (h.shot y).ε (h.shot y).z = Forecast.terminal c β y.ε y.z := by
  unfold Forecast.terminal
  rw [h.N, h.shot_state y le_rfl, h.shot_energyAt y]

theorem shot_cost (hs : s < c.N) :
    c'.cost a R δ (h.shot y).r s = c.cost a R δ y.r s :=
  h.cost a R δ y.r hs.le

theorem shot_losses :
    Set.EqOn (c'.cost a R δ (h.shot y).r) (c.cost a R δ y.r) (Set.Iio c.N) :=
  fun _ hs => h.shot_cost y hs

theorem shot_reduced :
    c'.reduced a R β ω δ (h.shot y).r = c.reduced a R β ω δ y.r :=
  h.reduced a R β ω δ y.r

theorem shot_controls (hc : c.Controls a R β A U ω δ y.r) :
    c'.Controls a R β A U ω δ (h.shot y).r :=
  h.controls hc

theorem shot_parameters_at (e : Fin M) (i : c.Time e) :
    c'.parameters β (h.shot y).ε (h.shot y).z e (h.time e i) = c.parameters β y.ε y.z e i := by
  unfold Clock.parameters Clock.posAt Clock.velAt
  simp only [h.stamp, h.shot_state y (c.stamp_le e i)]

theorem shot_parameters_mem {Q : Set (ℝ × ℝ)}
    (hq : ∀ e i, c.parameters β y.ε y.z e i ∈ Q) :
    ∀ e i, c'.parameters β (h.shot y).ε (h.shot y).z e i ∈ Q := by
  intro e i
  obtain ⟨k,rfl⟩ := h.time_surjective e i
  rw [h.shot_parameters_at]
  exact hq e k

omit h [NeZero p] in
private theorem parameters_heq {L L' : UniformInverse.Layout (K p σ) (Fin M)}
    (hm : L' = L) {x : Bootstrap.Parameters L' Pair} {z : Bootstrap.Parameters L Pair}
    (ha : ∀ e (i' : Times L' e) (i : Times L e), i'.val = i.val → x e i' = z e i) :
    HEq x z := by
  subst L'
  exact heq_of_eq (funext fun e => funext fun i => ha e i i rfl)

theorem shot_parameters :
    HEq (c'.parameters β (h.shot y).ε (h.shot y).z) (c.parameters β y.ε y.z) := by
  apply parameters_heq h.m
  intro e k i hk
  rw [show k = h.time e i from Subtype.ext hk, h.shot_parameters_at y]

end Kirchhoff.Unified.Stage.Restore.Clock.Retiming
