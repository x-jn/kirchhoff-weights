module

public import Unified.WaitFlights
public import Unified.WaitBox

@[expose] public section

/-! # A finite correction on the actual signed orbit -/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Coupled (Param factors itinerary)
open Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast (Parameter Orbit)
open Kirchhoff.Unified.Select (candidateStart transfers readings)
open Kirchhoff.Unified.Stage.Bootstrap (EdgeDrift pureWeight)
open Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ R : ℝ} {p K M k : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {ω : Label → ℝ}

variable {γₐ : ℝ → ℝ} {Uₐ Sₐ Hₐ : ℕ → ℝ} {ϑₐ : ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "δ₁" => dragOf β₁ ω γₐ
local notation "b₁" => factors z
local notation "S₀" => Sₐ
local notation "H₁" => Hₐ
local notation "V₁" => Uₐ
local notation "route₀" => itinerary s.P b₁
local notation "A₀" => Forecast.Native.physical s.m s.a 1 (18/5) ω R

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1800000 in
theorem Plan.Row.first_correct (hw : u.Row R ϑₐ γₐ Uₐ Sₐ Hₐ)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (x : u.RowHist R ω γₐ Sₐ Hₐ 0)
    (hm₀ : Forecast.Model s.a R (μ/4) β₁ E₁ b.Z (b.N*b.N) u.ξ V₁ S₀ H₁ ω γₐ K
      (width K) 0 (closedBall (β₁,E₁) s.δ) (A₀ 0) (A₀ (0+1)) x.terminal) :
    History.CanCorrect (History.afterShot (u.RowGood R ω γₐ Uₐ Sₐ Hₐ)) route₀ K u.levels u.θ u.α₀
      u.Z V₁ x (History.proposal x s.X b₁ K (A₀ 0) (A₀ (0+1))) := by
  intro k hs hprot
  let e := Weights.Phase.schedule S₀ H₁ x.extras 0 k
  let out := Weights.Phase.outgoing S₀ H₁ e
  let cl := signedClock s.P p (0+1) S₀ H₁ out
  let g := candidateStart s.a R β₁ ω γₐ K 0 (A₀ 0) (A₀ (0+1)) x.terminal
  let path := fun i => signedValue b₁ s.X s.frame (cl.m.kind i)
  have hf := hw.frequencies ω hω
  have hp := (selected_clocks s.P p hs).2
  have ht := (u.row_initial x).1
  obtain ⟨hmodel,hdrift⟩ := hw.box_initial hω hs hm₀ ht
  obtain ⟨τ,runs,hτ,hx₁,hm,hy,hsurvey,w,hw'⟩ :=
    hw.flights (M := 0) (out := out) (W₁ := 0) (loss := 0) (r := ⟨0,0,0,0⟩)
      hω hm₀ hs hprot hp rfl hmodel hdrift
      (fun _ _ => Clock.EarlierShot.empty cl _ _ _) (fun h => (lt_irrefl _ h).elim)
  obtain ⟨t,y,_,hr,hy'⟩ := hw.data.first_measured (c := cl) (e := e) (φ := path)
    (X₁ := g.samples cl 0 E₁ 0)
    u.fits u.primary u.secondary hw.energy hw.moments c.calibrated.room (u.inner.trans u.outer)
    u.band.chosen.factor_inside rfl hp rfl u.band.large u.band.chosen.2.2.2.1 s.cuts.pos
    c.aperture.radius hτ hf hm₀ hmodel hdrift hm hx₁ hy w (fun t => (hw' t).2.1)
    ⟨u.angle.le,le_rfl⟩ hsurvey
  refine u.row_finish x k y hy' ?_
  rw [hr]
  exact (hw' t).1

end Damping.Clusters.Certified
