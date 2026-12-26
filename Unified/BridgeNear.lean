module

public import Unified.BridgeScale

@[expose] public section

/-! # The three-coordinate trial box stays within the signed arc radius -/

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
open Kirchhoff.Weights.Inverse (Energy)
open Kirchhoff.Unified.Stage.Bootstrap (Parameters Prefix)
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

set_option maxRecDepth 4096 in
theorem AtPlan.active (h : d.AtPlan u B C)
    (hp : Allowed S₁ H₁ (width K) out)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (hm : Prefix (kind := cl.m.kind) (S₀ := cl.short) (H₀ := cl.long) (p := cl.out)
      I s.a d.R (μ/4) u.D V₁ X ref₀ model)
    (hin : ∀ e i, model e i ∈ closedBall (β₁,E₁) (u.ν/2)) :
    ∀ t : (box₀).box, ∀ e (i : cl.Time e),
      ‖t.val.1 e i - (ideal₀) e i‖ ≤ u.ψ := by
  have hdata := h.hw.data.data
  have ht := hdata.scales.trial
  obtain ⟨hD,hJ,_,hL,_⟩ := ht.const
  have hg := h.hw.data.launch
  let box := box₀
  subst cl
  let w := signedClock s.P p (M+1) S₁ H₁ out
  have hr := (hdata.half_reference hp ht.room.1.le M).1
  exact Clock.active_near (c := w) (B := box) hg.opening ht.ready u.fits.uniform.radius.pos
    hJ hD hL rfl rfl (fun _ _ => rfl) (hm.model ht.ready.toSchedule hD)
    hr (mem_closedBall_self (div_nonneg ht.room.1.le (by norm_num))) hin
    (fun e i => (mem_closedBall.mp (hin e i)).trans hg.gap)
    (signed_nominal c.calibrated.room ht.ready.apos s.frame u.band.chosen.factor_inside w.m)

theorem AtPlan.energy (h : d.AtPlan u B C)
    (hcl : cl = signedClock s.P p (M+1) S₁ H₁ out)
    (he : ∀ i, |E₀ i - E₁| ≤ 3 * u.ψ / 4) :
    ∀ i, |E₀ i - E₁| + (box₀).energyRad i ≤ u.ψ := by
  have ht := h.hw.data.data.scales.trial
  have hr := ht.ready
  have hc := Bootstrap.cap_nonneg hr.apos u.band.positive ht.const.2.2.1
  intro n
  have hv := he n
  subst cl
  have hw := (hr.weight_le (p := out) (M := M) (s := n.val)
    (Nat.le_of_lt_succ n.isLt)).trans
    (mul_le_mul_of_nonneg_left (hr.err_le _) (by norm_num : (0:ℝ) ≤ 2))
  have hr' := (mul_le_mul_of_nonneg_left hw hc).trans h.hw.data.launch.opening.energy
  exact (add_le_add hv hr').trans_eq (by ring)

end PacketScale
end Damping.Clusters.Certified
