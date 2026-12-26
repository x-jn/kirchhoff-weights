module

public import Unified.WaitHistory
public import Unified.ForecastInitial
public import Unified.ForecastRadius
public import Unified.InverseOldComparisons

@[expose] public section

/-!
# Forecast box and drift on the selected physical clock

The smaller forecast tolerance may be enlarged to half the trial
radius. On a nonempty prefix the sampled parameters are exactly
the splice of the restored history and the new prediction.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Directions
open Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap Metric
open Forecast (Parameter Orbit)

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ : ℝ} {p K : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {R : ℝ} {ω : Label → ℝ} {M n : ℕ}
    {r : HalfStay.Route} {X : Label → ℕ → Op}
    {Z : ℕ → Label → ℕ → Op} {η v : ℝ} {e : ℕ → ℕ}
    {F G : Parameter → Orbit Label} {Q : Set Parameter} {t : Forecast.State Label}

variable {γₐ : ℝ → ℝ} {Uₐ Sₐ Hₐ : ℕ → ℝ} {ϑₐ : ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "δ₁" => dragOf β₁ ω γₐ
local notation "S₁" => Sₐ
local notation "H₁" => Hₐ
local notation "U₁" => Uₐ
local notation "b₁" => factors z
local notation "ex" i => Weights.Phase.schedule S₁ H₁ e i n
local notation "out₁" i => Weights.Phase.outgoing S₁ H₁ (ex i)
local notation "cl₁" i => signedClock s.P p (i+1) S₁ H₁ (out₁ i)
local notation "pred" i => Forecast.Model s.a R (μ/4) β₁ E₁ b.Z (b.N*b.N) u.ξ
  U₁ S₁ H₁ ω γₐ K (width K) i Q F G t
local notation "start₁" i => Select.candidateStart s.a R β₁ ω γₐ K i F G t
local notation "ball₁" => closedBall (β₁,E₁) (u.ν/2)

set_option maxRecDepth 4096 in
theorem Plan.Row.box_initial (h : u.Row R ϑₐ γₐ Uₐ Sₐ Hₐ)
    (_hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (hs : Select.Selected r S₁ H₁ e K 0 X Z η v n)
    (hmodel : pred 0) (ht : t = Forecast.empty E₁) :
    let cl := cl₁ 0
    let g := start₁ 0
    let V := fun i => signedValue b₁ s.X s.frame (cl.m.kind i)
    cl.BoxModel s.a R (μ/4) β₁ u.radii.B₁ u.D U₁ K
      (cl.forecastBox g 0 V s.a R (μ/4) μ u.κ.leading u.q.J E₁ U₁ K 0)
      (g.samples cl 0 E₁ 0) (signedTable cl.m b₁ s.X s.frame) ball₁ ∧
    EdgeDrift (Clock.forecast (c := cl) β₁ (g.samples cl 0 E₁ 0))
      (pureWeight cl.m s.a R U₁ S₁ H₁ (out₁ 0)) b.drift :=
  h.data.data.empty_initial u.fits.budget (selected_clocks s.P p hs).2
    c.calibrated.room.bound.le (zero_le_one.trans u.accuracy) u.κ.leading_nonneg
    (le_sub_iff_add_le.mpr u.secondary.endpoint) (hmodel.enlarge u.close) ht (le_max_right ..)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Plan.Row.box_history (h : u.Row R ϑₐ γₐ Uₐ Sₐ Hₐ)
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (hs : Select.Selected r S₁ H₁ e K (M+1) X Z η v n)
    (hmodel : pred (M+1))
    (y : (cl₁ (M+1)).before.Shot s.a R β₁ (μ/4) μ E₁ s.d c.T ω δ₁)
    (hy : u.RowData R ω γₐ Uₐ (cl₁ (M+1)).before (ex (M+1)) y)
    (ht : t = Forecast.terminal (cl₁ (M+1)).before β₁ y.ε y.z) :
    let cl := cl₁ (M+1)
    let g := start₁ (M+1)
    let V := fun i => signedValue b₁ s.X s.frame (cl.m.kind i)
    let W := fun l j => cl.before.state β₁ y.ε y.z j l
    let loss := cl.before.cost s.a R δ₁ y.r
    cl.BoxModel s.a R (μ/4) β₁ u.radii.B₁ u.D U₁ K
      (cl.incumbentBox y g V u.κ.leading u.q.J U₁ K)
      (g.samples cl W E₁ loss) (signedTable cl.m b₁ s.X s.frame) ball₁ ∧
    EdgeDrift (Clock.forecast (c := cl) β₁ (g.samples cl W E₁ loss))
      (pureWeight cl.m s.a R U₁ S₁ H₁ (out₁ (M+1))) b.drift ∧
    Clock.forecast (c := cl) β₁ (g.samples cl W E₁ loss) =
      cl.spliceParam g (cl.before.parameters β₁ y.ε y.z) := by
  intro cl g V W loss
  have hd : Dynamics cl.before s.a R (μ/4) β₁ E₁ s.A c.T U₁ ω δ₁ y.ε y.z y.r :=
    History.dynamics (idx := ⟨ω⟩) (γ := γₐ) (e := ex (M+1))
      (tag := tags (signs s.P)) (p := p) (M := M) y (h.phase.boxes ω hω M)
  have hb := h.data.data.shot_initial u.fits.budget (selected_clocks s.P p hs).2
    c.calibrated.room.bound.le (zero_le_one.trans u.accuracy) u.κ.leading_nonneg
    (le_sub_iff_add_le.mpr u.secondary.endpoint) (hmodel.enlarge u.close) y ht hd hy.pureBound
    (le_max_right ..)
  refine ⟨hb.1,hb.2,?_⟩
  have hr := Forecast.roots y h.data.data.scales.base.toSchedule hd.positive
  exact g.forecast_splice cl (K := K) (β := β₁) (ε := y.ε) (z := y.z)
    (loss := loss) (E := E₁) rfl rfl (Forecast.energy_history y)
    (fun i j => (hr _ (cl.before.stamp_le i j)).1)
    (fun i j => (hr _ (cl.before.stamp_le i j)).2)

end Damping.Clusters.Certified
