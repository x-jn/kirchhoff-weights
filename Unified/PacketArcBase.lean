module

public import Unified.BridgeNear
public import Unified.PacketFutureOutputNear

@[expose] public section

/-!
# Nearness of the input from the old solution in the enlarged clock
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
open Kirchhoff.Weights.Inverse (Energy Shots threshold reserve)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix EdgeDrift)
open Metric Filter

variable {d : PacketScale s U w} {cl : Clock Bool p (M+1)} {out : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)
local notation "S₁" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "V₁" => s.trialU d.R

variable {X : cl.State} {Z : cl.SideValues} {E₀ : Energy cl.N}
  {model : Parameters cl.m (ℝ × ℝ)}

local notation "box₀" => cl.trial s.a d.R (μ/4) μ u.κ.leading u.q.J E₁ V₁ K X Z E₀
local notation "ref₀" => signedTable cl.m (factors z) s.X s.frame
local notation "ideal₀" => fun e (i : cl.Time e) =>
  signedPath s.P (factors z) s.frame (cl.m.kind e) i.val

namespace PacketScale


set_option warningAsError true
set_option maxRecDepth 4096 in
theorem AtPlan.fixed_active
    (hw : d.AtPlan u B C)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ X ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2)) :
    ∀ l (i : cl.Time l), ‖X l i - (ideal₀) l i‖ ≤ u.ψ := by
  subst cl
  let v := signedClock s.P p (M+1) S₁ H₁ out
  have h := hw.hw.data.data
  have hr := (h.at_clock (c := v) rfl hp).1
  have ht := h.scales.trial
  obtain ⟨hc,hj,hh,hl,_⟩ := ht.const
  have hu := hm.model ht.ready.toSchedule hc
  have hμ := ht.ready.alpha.trans ht.calm.1.gap
  have hD := Bootstrap.coarse_ge ht.ready.apos hμ hh hj hl u.D
  intro l i
  change ‖X l i - signedPath s.P (factors z) s.frame (v.m.kind l) i.val‖ ≤ u.ψ
  rw [← signed_nominal c.calibrated.room ht.ready.apos s.frame u.band.chosen.factor_inside v.m l i]
  refine ht.packet_active (cl := v) (Y := X) hw.hw.data.launch u.fits.uniform.radius.pos
    le_rfl hr hin ?_ l i
  intro e i j
  exact (hu e i j).trans (mul_le_mul_of_nonneg_left hD
    (mul_nonneg (ht.ready.radius_pos ..).le (UniformInverse.Profile.weight_pos ..).le))

end PacketScale
end Damping.Clusters.Certified
