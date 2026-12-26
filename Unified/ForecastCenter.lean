module

public import Unified.ForecastSplice
public import Unified.RestoreClock
public import Unified.StageEnergyBox

@[expose] public section

/-!
# Centers in the signed clock

Active coordinates are indexed by readings. Passive coordinates are
indexed by slot and chronological time, energies just by chronological
time. The trial point may use the old values through the shared middle,
even when some of the new passive centers there are zero.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast

open Cascade (Label)
open Cascade.Directions Stage
open Damping.Extension (update)
open Cascade.UniformInverse (first last)

variable {σ : Type} {p M : ℕ} [NeZero p] (c : Restore.Clock σ p (M+1))

/-- The inputs to the appended edge, with the two periodic families
already expressed in the source clock. -/
structure Start where
  b : Scale Label
  P : Parameter → Orbit Label
  Q : Parameter → Orbit Label
  t : State Label

namespace Start

variable (g : Start)

def z := retain g.b.old g.t

def state (n r : ℕ) := trajectory g.b g.P g.Q g.z n r

def param (n r : ℕ) := params g.b g.P g.Q g.z n r

def newLoss (n : ℕ) := forecastLoss g.b g.P g.Q g.z n

def centerY (Y : c.State) (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair) :
    c.State := fun e i =>
  if e.val < M then Y e i else
    φ e i.val (g.param (c.out M) (c.stamp e i - c.center M))

def centerZ (X : Label → ℕ → Pair) (d : c.Slot) (u : d.Local c.N) : Pair :=
  if d.index u < c.center M then X (c.slotLabel d) (d.index u) else
    (g.state (c.out M) (d.index u - c.center M)).z (c.slotLabel d)

def centerE (E : ℝ) (loss : ℕ → ℝ) : Weights.Inverse.Energy c.N :=
  energyUpdate E (model loss (g.newLoss (c.out M)) (c.center M)) c.N

theorem centerY_old (Y : c.State) (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    {e : Fin (M+1)} (he : e.val < M) (i : c.Time e) :
    g.centerY c Y φ e i = Y e i := ite_eq_left he

theorem centerY_new (Y : c.State) (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    {e : Fin (M+1)} (he : e.val = M) (i : c.Time e) :
    g.centerY c Y φ e i = φ e i.val (g.param (c.out M) (i.val + (c.out M:ℤ)).toNat) := by
  rw [centerY,ite_eq_right (by omega),c.stamp_eq]
  change φ e _ (g.param _ (c.center e.val + (i.val + (c.out e.val:ℤ)).toNat - _)) = _
  rw [he,Nat.add_sub_cancel_left]

theorem centerY_first (Y : c.State) (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair)
    {e : Fin (M+1)} (he : e.val = M) :
    g.centerY c Y φ e (first _ _) = φ e (-(c.out M:ℤ)) (view g.b g.z) := by
  rw [centerY,ite_eq_right (by omega),c.stamp_first,he,Nat.sub_self]
  change φ e (-(c.out e.val:ℤ)) (view g.b (trajectory g.b g.P g.Q g.z (c.out M) 0)) = _
  rw [he,trajectory_zero]

theorem centerZ_before (X : Label → ℕ → Pair) (d : c.Slot) (u : d.Local c.N)
    (hu : d.index u < c.center M) :
    g.centerZ c X d u = X (c.slotLabel d) (d.index u) := ite_eq_left hu

theorem centerZ_after (X : Label → ℕ → Pair) (d : c.Slot) (u : d.Local c.N)
    (hu : c.center M ≤ d.index u) :
    g.centerZ c X d u = (g.state (c.out M) (d.index u - c.center M)).z (c.slotLabel d) :=
  ite_eq_right (not_lt.mpr hu)

theorem centerZ_shared (X : Label → ℕ → Pair) (d : c.Slot) (u : d.Local c.N)
    (hu : d.index u = c.center M) :
    g.centerZ c X d u = if c.slotLabel d ∈ g.b.old then g.t.z (c.slotLabel d) else 0 := by
  rw [g.centerZ_after c X d u hu.ge,hu,Nat.sub_self,state,trajectory_zero]
  rfl

theorem centerZ_plane (X : Label → ℕ → Pair) (d : c.Slot) (u : d.Local c.N) :
    asPair.symm (g.centerZ c X d u) = onEdge g.b g.P g.Q g.z (c.out M) (c.slotLabel d)
      (c.center M) (fun j => asPair.symm (X (c.slotLabel d) j)) (d.index u) := by
  rw [centerZ,onEdge]
  split <;> rfl

omit [NeZero p] in
theorem centerE_before (E : ℝ) (loss : ℕ → ℝ) (j : Fin (c.N+1)) (hj : j.val ≤ c.center M) :
    g.centerE c E loss j = update E loss j.val :=
  model_before _ _ hj E

omit [NeZero p] in
theorem centerE_after {E : ℝ} {loss : ℕ → ℝ} (ht : g.t.energy = update E loss (c.center M))
    (j : Fin (c.N+1)) (hj : c.center M ≤ j.val) :
    g.centerE c E loss j = (g.state (c.out M) (j.val - c.center M)).energy := by
  have h := model_after loss (s := g.z) (c := c.center M) (E := E) ht
    g.b g.P g.Q (c.out M) (j.val-c.center M)
  rw [Nat.add_sub_of_le hj] at h
  exact h

end Start
end Kirchhoff.Unified.Forecast
