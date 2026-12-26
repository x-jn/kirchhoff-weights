module

public import Unified.PacketArcScale
public import Unified.PacketArcConserve
public import Unified.PacketFutureOutputBounds

@[expose] public section

/-!
# Verification of the old packet and moment bounds at the chosen scale
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Cluster (tolerance retained rootBudget rootBudget_le spectralParam)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {cl : Clock Bool p M} {V : ℝ}
    {A : Finset Label} {x : support M → Weights.Cluster.Pair} {ρ : ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R
local notation "r₀" => (fun j : support M => d.radius j.val)
local notation "ε₀" => (fun j : support M => Waits.cutoff (μ/4) cl.short j.val.fst)
local notation "R₀" => (fun j : support M => s.A * d.radius j.val)

set_option warningAsError true

theorem AtPlan.packet_prices (hw : d.AtPlan u B C)
    (hs : ArcScale s.a d.R (μ/4) s.A c.H c.T u.ψ S₁)
    (hS : cl.short = S₁) (hH : cl.long = H₁)
    (hX : ∀ j ∉ retained M A, ‖x j‖ ≤ ε₀ j)
    (hE : |V-E₁| ≤ u.ψ) (hρ : |ρ| ≤ 1) :
    rootBudget 4 E₁ V (fun j => tolerance (r₀ j)) (retained M A) x ≤ 2*u.ψ ∧
    Arc.PacketFace.passiveRate c.H c.T A r₀ R₀ ε₀ ≤ u.ψ ∧
    (∀ j ∉ retained M A, ∀ᵐ q ∂d.F.windows.law (d.F.curve beta_one d.inside) j.val,
      |q.val.1 * ρ| ≤ R₀ j) ∧
    (∀ j, 0 ≤ R₀ j) ∧
    (∀ j, tolerance (r₀ j) ≤ ε₀ j) ∧ (∀ j, ε₀ j ≤ 1) := by
  obtain ⟨_,hr,_,he,hcut,_⟩ := hw.output_window hS hH 0
  refine ⟨rootBudget_le hX ((abs_sub_comm ..).trans_le hE) ?_,?_,?_,
    fun j => mul_nonneg (zero_le_one.trans s.cap) (zero_le_one.trans (hr j)),he,hcut⟩
  · rw [hS]
    exact hs.root M
  · rw [hS]
    exact hs.offset M A
  intro j _
  filter_upwards [d.F.frequency_ae beta_one d.inside j.val] with q hq
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hρ).trans (hq.trans (d.readings.cap _))

theorem AtPlan.packet_step (hw : d.AtPlan u B C)
    (hH : cl.long = H₁) (hs : Stage.Schedule s.a d.R V₁ cl.short cl.long) (n : ℕ) :
    Stage.radius s.a d.R V₁ cl.short cl.long cl.out n ≤ u.ψ := by
  refine (hs.err_le _).trans ?_
  rw [hH]
  exact hw.hw.data.launch.opening.rate

end Damping.Clusters.Certified.PacketScale
