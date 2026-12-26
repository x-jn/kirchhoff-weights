module

public import Unified.PacketFutureShot
public import Damping.SpectralOldShot
public import Damping.SpectralPacketRates

@[expose] public section

/-!
# Retained packet periods, including the empty history

A single transfer table covers both branches of the induction.
At length zero the interval of retained periods is empty and every
entry is the identity, even outside the first packet support.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (FrequencyBudget)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

open Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Cluster (stageWeight)


open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified.Forecast (Parameter)
open Kirchhoff.Unified.Select (transfers connectionPeriod)
open Kirchhoff.Weights.Old (Period)
open Kirchhoff.Weights.Cluster (spectralParam)
open Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem (OldHistory)

namespace PacketScale

variable {d : PacketScale s U w} {X : Type*}
    {e out : ℕ → ℕ} {T : Label → ℕ → Directions.Op}

def Held (d : PacketScale s U w) (u : Plan b μ K z) (cl : Clock Bool p (M+1))
    (hN : 0 < cl.N) (hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long)
    (f : X → cl.Path) (κ : X → ℕ → d.fibers (support (M+1)) → ℝ)
    (e : ℕ → ℕ) (T : Label → ℕ → Directions.Op) : Prop :=
  let S := s.trialS d.R
  let H := s.trialH d.R
  let a := d.system c cl hN (fun _ => 1) hs
  ∃ P : ℕ → Period, T = Transfer.table s.a d.R (1/2000) γ d.ω S H
      (Weights.Phase.outgoing S H e) (middle S H e M) P ∧
    (∀ j, j+1 < cl.center M → (P j).curve 1 = (P (j+1)).curve 0) ∧
    ∀ t, ∀ j < cl.center M, a.TracksPeriod (f t) (κ t) j b.Z
      (u.oldRate * cl.trialWeight s.a d.R (μ/4) (s.trialU d.R) K j) (P j)

theorem held_zero (d : PacketScale s U w) (u : Plan b μ K z) (cl : Clock Bool p (0+1))
    (hN : 0 < cl.N) (hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long)
    (f : X → cl.Path) (κ : X → ℕ → d.fibers (support (0+1)) → ℝ) :
    d.Held u cl hN hs f κ e (fun _ _ => 1) := by
  refine ⟨fun _ => ⟨0,0⟩, ?_, fun _ _ => rfl, ?_⟩
  · funext i j
    simp [Transfer.table,Damping.Transfer.plane]
  · intro t j hj
    simp at hj

variable {cl : Clock Bool p (M+1)} {hN : 0 < cl.N}
    {hs : Stage.Schedule s.a d.R (s.trialU d.R) cl.short cl.long}
    {f : X → cl.Path} {κ : X → ℕ → d.fibers (support (M+1)) → ℝ}

local notation "a₀" => d.system c cl hN (fun _ => 1) hs
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

theorem held_of_history {x : PacketShot d c p M} {P : ℝ} (h : x.Valid u B C e)
    (hr : Clock.RetainedClock x.cl cl)
    (hprev : ∀ t, OldHistory (b := s.a) (R := d.R) (D := fun i => spectralParam β₁ γ (d.ω i))
      (ν := d.F.windows.law (d.F.curve beta_one d.inside)) x.g a₀ (μ/4) V₁ K P b.Z
      u.oldRate x.path (f t) x.κ (κ t)) :
    d.Held u cl hN hs f κ e x.transfer :=
  ⟨x.periods,h.table,h.joined_prefix hr,fun t => (hprev t).hold⟩

end PacketScale
end Damping.Clusters.Certified
