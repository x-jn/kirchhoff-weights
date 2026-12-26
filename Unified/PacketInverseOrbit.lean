module

public import Unified.PacketBandsSolved

@[expose] public section

/-!
# Recovering the active orbit and the common line estimates from a recorded shot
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

open Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (itinerary)
open Kirchhoff.Weights.Phase

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "route₀" => itinerary s.P (factors z)
local notation "P₀" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B false
local notation "Q₀" => periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B true


theorem Solved.return_orbit (h : x.Solved u B C e) :
    Weights.Inverse.Orbit x.cl.m (x.cl.report (x.g.response x.path x.κ)) x.path.1 := by
  intro j i i' hij
  funext l
  have ht := x.cl.stamp_succ j hij
  have hs : x.cl.stamp j i < x.cl.N := by
    show x.cl.stamp j i + 1 ≤ x.cl.N
    rw [← ht]
    exact x.cl.stamp_le j i'
  let k : support M := ⟨x.cl.label j i' l,active_subset j.isLt (x.cl.label_active j i' l)⟩
  have hk : k ≠ x.cl.marked x.g.start (x.cl.stamp j i+1) := by
    intro he
    apply x.cl.label_ne_low j i' l
    have hc := congrArg Subtype.val he
    rw [x.cl.marked_val x.g.start hs] at hc
    rw [ht]
    exact hc
  rw [x.cl.report_eq _ j hij,← x.cl.read_active h.record.matches_path j i' l,ht]
  exact (h.agreement.other _ hs k hk).trans (x.g.response_apply x.path x.κ _ k).symm

theorem Solved.close (h : x.Solved u B C e) :
    Weights.Inverse.BandsClose x.cl.m P₀ Q₀ (x.cl.bandProducts e K x.transfer) u.θ := by
  have hsel := u.band.chosen.2.2.2.1
  obtain ⟨h₁,h₂⟩ := x.cl.selected_periods (congrArg Clock.tag x.fixed) hsel
  exact x.cl.bandProducts_close (b.guide u.band.chosen s.r le_rfl).route
    u.band.large u.angle.le h.record.bands h.record.det
    hsel.profiles.hyper_left hsel.profiles.hyper_right h₁ h₂

end PacketShot
end Damping.Clusters.Certified
