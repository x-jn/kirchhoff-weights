module

public import Unified.PacketForecastReady
public import Unified.PacketSampleRetained
public import Unified.ForecastSigned

@[expose] public section

/-!
# The three centres of a packet trial

The active variables use the old physical points and then the signed
reference along the predicted two-parameter path. The passive variables
switch to the retained packet at the common middle. The energy variable
is a single cumulative sum with the same switch of loss functions.
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (Parameter inClock)
open Kirchhoff.Unified.Forecast.Packet (trajectory forecastLoss retainedPoint)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {p M K : ℕ} [NeZero p]
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}

/-- Previous physical centres, costs and readings, together with the
packet state from which the forecast starts. -/
structure PastData (d : PacketScale s U w) (K M : ℕ) where
  X : Label → ℕ → Directions.Pair
  loss : ℕ → ℝ
  source : ℕ → ℕ → Parameter
  state : Forecast.Packet.State d.points d.radius

namespace PastData

variable (g : PastData d K M) (cl : Clock Bool p (M+1)) (z : Param p)

local notation "E₁" => (1001/2000 : ℝ)
local notation "P₀" => inClock s.a M M (d.forecastOrbit M)
local notation "Q₀" => inClock s.a M (M+1) (d.forecastOrbit (M+1))
local notation "b₀" => d.forecast K M
local notation "l₀" => Fin.last M
local notation "ref₀" => signedValue (factors z) s.X s.frame

abbrev path := trajectory b₀ P₀ Q₀ g.state (cl.out M)

abbrev params := Forecast.Packet.params b₀ P₀ Q₀ g.state (cl.out M)

def cost := Forecast.model g.loss (forecastLoss b₀ P₀ Q₀ g.state (cl.out M)) (cl.center M)

def model : Bootstrap.Parameters cl.m Parameter := fun e i =>
  if e.val < M then g.source e.val (cl.stamp e i)
  else g.params cl (cl.stamp e i - cl.center M)

def Y : cl.State := fun e i =>
  if e.val < M then cl.prefixValues g.X e i
  else ref₀ (cl.m.kind e) i.val (g.params cl (cl.stamp e i - cl.center M))

def Z : cl.SideValues := fun l j =>
  if l.index j < cl.center M then g.X (cl.slotLabel l) (l.index j)
  else retainedPoint b₀ (g.path cl (l.index j - cl.center M)) (cl.slotLabel l)

def E : Energy cl.N := energyUpdate E₁ (g.cost cl) cl.N

theorem Y_old (e : Fin (M+1)) (he : e.val < M) (i : cl.Time e) (j : cl.Axis e) :
    g.Y cl z e i j = g.X (cl.label e i j) (cl.stamp e i) := by
  rw [Y,ite_eq_left he]
  rfl

theorem Y_last (i : cl.Time l₀) (k : cl.Axis l₀) :
    g.Y cl z l₀ i k = ref₀ (cl.m.kind l₀) i.val
      (g.params cl (cl.stamp l₀ i - cl.center M)) k := by
  rw [Y,ite_eq_right (show ¬(Fin.last M).val < M from lt_irrefl _)]

theorem model_old (e : Fin (M+1)) (he : e.val < M) (i : cl.Time e) :
    g.model cl e i = g.source e.val (cl.stamp e i) :=
  ite_eq_left he

theorem model_last (i : cl.Time l₀) :
    g.model cl l₀ i = g.params cl (cl.stamp l₀ i - cl.center M) :=
  ite_eq_right (show ¬(Fin.last M).val < M from lt_irrefl _)

theorem Z_old (l : cl.Slot) (j : l.Local cl.N) (hj : l.index j < cl.center M) :
    g.Z cl l j = g.X (cl.slotLabel l) (l.index j) :=
  ite_eq_left hj

theorem Z_new (l : cl.Slot) (j : l.Local cl.N) (hj : cl.center M ≤ l.index j) :
    g.Z cl l j =
      retainedPoint b₀ (g.path cl (l.index j - cl.center M)) (cl.slotLabel l) :=
  ite_eq_right (not_lt.mpr hj)

omit [NeZero p] in
theorem cost_old (i : ℕ) (hi : i < cl.center M) :
    g.cost cl i = g.loss i := ite_eq_left hi

omit [NeZero p] in
theorem cost_new (i : ℕ) (hi : cl.center M ≤ i) :
    g.cost cl i = forecastLoss b₀ P₀ Q₀ g.state (cl.out M) (i-cl.center M) :=
  ite_eq_right (not_lt.mpr hi)

omit [NeZero p] in
theorem E_zero : g.E cl 0 = E₁ := energyUpdate_zero ..

omit [NeZero p] in
theorem E_step (n : Fin cl.N) :
    g.E cl n.succ = g.E cl n.castSucc - g.cost cl n.val := energyUpdate_succ ..

omit [NeZero p] in
theorem E_old (i : Fin (cl.N+1)) (hi : i.val ≤ cl.center M) :
    g.E cl i = Extension.update E₁ g.loss i.val :=
  Forecast.model_before _ _ hi _

omit [NeZero p] in
theorem E_new (hs : g.state.energy = Extension.update E₁ g.loss (cl.center M))
    (i : Fin (cl.N+1)) (hi : cl.center M ≤ i.val) :
    g.E cl i = (g.path cl (i.val-cl.center M)).energy := by
  have h := Forecast.Packet.model_after g.loss hs b₀ P₀ Q₀ (cl.out M) (i.val-cl.center M)
  rw [Nat.add_sub_of_le hi] at h
  exact h

end PastData
end Damping.Clusters.Certified.PacketScale
