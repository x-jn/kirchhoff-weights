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
theorem Plan.Row.subsequent_correct (hw : u.Row R ϑₐ γₐ Uₐ Sₐ Hₐ)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (x : u.RowHist R ω γₐ Sₐ Hₐ (M+1)) (hx : History.afterShot (u.RowGood R ω γₐ Uₐ Sₐ Hₐ) (M+1) x)
    (hm₀ : Forecast.Model s.a R (μ/4) β₁ E₁ b.Z (b.N*b.N) u.ξ V₁ S₀ H₁ ω γₐ K
      (width K) (M+1) (closedBall (β₁,E₁) s.δ) (A₀ (M+1)) (A₀ ((M+1)+1)) x.terminal) :
    History.CanCorrect (History.afterShot (u.RowGood R ω γₐ Uₐ Sₐ Hₐ)) route₀ K u.levels u.θ u.α₀
      u.Z V₁ x (History.proposal x s.X b₁ K (A₀ (M+1)) (A₀ ((M+1)+1))) := by
  intro k hs hprot
  let e := Weights.Phase.schedule S₀ H₁ x.extras (M+1) k
  let out := Weights.Phase.outgoing S₀ H₁ e
  let cl := signedClock s.P p ((M+1)+1) S₀ H₁ out
  let g := candidateStart s.a R β₁ ω γₐ K (M+1) (A₀ (M+1)) (A₀ ((M+1)+1)) x.terminal
  let path := fun i => signedValue b₁ s.X s.frame (cl.m.kind i)
  have hf := hw.frequencies ω hω
  have hp := (selected_clocks s.P p hs).2
  obtain ⟨y,hy,ht,hu,_⟩ := u.row_project x hx hs (Nat.succ_pos _)
  obtain ⟨hmodel,hdrift,hparam⟩ := hw.box_history hω hs hm₀ y hy ht
  let X := fun i j => cl.before.state β₁ y.ε y.z j i
  let loss := cl.before.cost s.a R δ₁ y.r
  obtain ⟨τ,runs,hτ,hx₁,hm,hyr,hsurvey,w,hw'⟩ :=
    hw.flights (M := M+1) (out := out) (W₁ := X) (loss := loss) (r := y.r)
      hω hm₀ hs hprot hp rfl hmodel hdrift
      (fun _ hτ => hy.earlier (c := cl) hτ hf hw.fourth u.unit u.amplitude u.boost)
      (fun _ => ⟨y,rfl,hu⟩)
  obtain ⟨t,y',_,hr,hy'⟩ := hw.data.history_measured (c := cl) (e := e) (φ := path)
    (Y := y) (X₁ := g.samples cl X E₁ loss)
    u.fits u.primary u.secondary hw.energy hw.moments c.calibrated.room (u.inner.trans u.outer)
    u.band.chosen.factor_inside rfl u.band.large u.band.chosen.2.2.2.1 s.cuts.pos
    c.aperture.radius hτ hf hm₀ ht hmodel hdrift hm hx₁ hyr w (fun t => (hw' t).2.1)
    ⟨u.angle.le,le_rfl⟩ (fun t => (hw' t).2.2.le) hy hparam hsurvey
  refine u.row_finish x k y' hy' ?_
  rw [hr]
  exact (hw' t).1

end Damping.Clusters.Certified
