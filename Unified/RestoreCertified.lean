module

public import Unified.RestoreCalibration
public import Unified.TrialClockBounds

@[expose] public section

/-!
# The physical opening at the selected constants

The same stopped family supplies the active comparisons, the passive
transfer measurements, and the loss estimates. Each lower bound on
the omitted speed uses its own established comparison window.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Parameters)
open Kirchhoff.Weights.Phase (width)
open Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ}

theorem ClockBounds.margin_le (c : ClockBounds s) : c.m^2 ≤ s.d^2/2 := by
  have h := pow_le_pow_left₀ c.floor.le c.sqrtBound 2
  nlinarith only [h,sq_nonneg s.d]

variable {p M K : ℕ} [NeZero p] {z : Param p}
    {μ ψ ν D H₀ Λ J κₜ κ R : ℝ} {q : Stage.Passive.Constants} {r : Radii}
    {u : ℕ → ℕ} {ω : Label → ℝ}

local notation "cl₀" => signedClock s.P p (M+1) (s.trialS R) (s.trialH R) u
local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "δ₁" => dragOf β₁ ω γ
local notation "b₁" => factors z
local notation "ref₁" => signedTable (Restore.Clock.m cl₀) b₁ s.X s.frame
local notation "basis₁" => localFreq s.a 1 (18/5) b₁

variable {X₁ : Parameters (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) u).m
      (Forecast.State Label)}
    {Y : (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) u).State}
    {Z : (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) u).SideValues}
    {E₀ : Energy (signedClock s.P p (M+1) (s.trialS R) (s.trialH R) u).N}

local notation "box₁" => Restore.Clock.trial cl₀ s.a R (μ/4) μ H₀ q.J E₁ (s.trialU R) K Y Z E₀

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem ClockBounds.open_trial (c : ClockBounds s)
    (hsel : s.Selected μ K z)
    (hfit : r.Fits s.P b₁ s.frame μ s.J s.d c.H c.T c.d c.v 1 ψ D H₀ Λ J ν)
    (hw : r.Works s.X b₁ s.frame R μ s.A c.T ν D s.J Λ κₜ H₀ κ ψ q K
      (width K) (s.trialU R) (s.trialS R) (s.trialH R))
    (hp : Allowed (s.trialS R) (s.trialH R) (width K) u)
    (hfreq : Sparse.FrequencyBox s.a R β₁ s.A s.L c.H ω γ
      (s.trialU R) (s.trialS R) (s.trialH R))
    (hω : ∀ i, |ω i - R * Ω s.a 1 (18/5) b₁ i| ≤ 1)
    (hmodel : (cl₀).BoxModel s.a R (μ/4) β₁ r.B₁ D (s.trialU R) K box₁ X₁ ref₁
      (closedBall (β₁,E₁) (ν/2))) :
    ∃ (τ : ℕ → ℝ) (runs : (box₁).box → Run), (cl₀).Centers s.P b₁ s.frame τ ∧
      (cl₀).Paired s.a R β₁ c.H E₁ ω δ₁ basis₁ (s.trialU R) 1 (fun _ => c.T)
        τ (fun _ => c.d) (fun _ => c.v) (fun t : (box₁).box => t.val) runs ∧
      (cl₀).BoxInputs s.a R (μ/4) β₁ E₁ s.d c.H c.T c.d c.v s.d ψ ω δ₁ basis₁
        (s.trialU R) 1 τ box₁ (fun e i => signedPath s.P b₁ s.frame ((cl₀).m.kind e) i.val) ∧
      (∀ t : (box₁).box, ∀ j ≤ (cl₀).N, 0 < (cl₀).margin β₁ t.val j) ∧
      (∀ j, (box₁).E₀ j + (box₁).energyRad j ≤ c.H) ∧
      (∀ t : (box₁).box, ∀ j ≤ (cl₀).N, s.d^2/2 ≤ (cl₀).margin β₁ t.val j) ∧
      (∀ t : (box₁).box, ∀ j ≤ (cl₀).N, s.δ^2/2 ≤ (cl₀).margin β₁ t.val j) ∧
      ∀ t : (box₁).box, ∀ j ≤ (cl₀).N, c.m^2 ≤ (cl₀).margin β₁ t.val j := by
  obtain ⟨τ,runs,hτ,hy,hx,hpos,hH,hδ,hη⟩ := hw.data.open_both (c := cl₀)
    (X₁ := X₁) (Y := Y) (Z := Z) (E₀ := E₀) rfl hp hsel.2.2.2.1
    s.room.toSectionRoom.toJointRoom.toRoom hsel.factor_inside (c.ideal hsel) c.aperture
    hfit.uniform hfreq hω hw.launch hmodel
  exact ⟨τ,runs,hτ,hy,hx,hpos,hH,hδ,hη,fun t j hj => c.margin_le.trans (hδ t j hj)⟩

end Damping.Clusters.Certified
