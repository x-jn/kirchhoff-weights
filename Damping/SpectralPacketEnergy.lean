module

public import Damping.SpectralPacketAnchors
public import Damping.SpectralPacketPast
public import Unified.PacketForecastSwitch

@[expose] public section

/-!
# A common bound for the energy centres at every node

Both the old and the predicted dissipation are bounded by a constant
times the chronological weight. One threshold for the fixed waiting
family covers all nodes.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Forecast.Packet (retainedPoint initial_point)
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {p M K : ℕ} [NeZero p]
    {Ω V : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Ω → ℝ} {d : PacketScale s U w}

open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (stage_parameter_scale)
open Filter Finset

variable {c : ClockBounds s} {b : BandBounds c} {μ B C : ℝ} {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ} {cl : Clock Bool p (M+1)}
    {x : PacketShot d c p M} {g : PacketScale.PastData d K M}

def BandBounds.energyFactor (b : BandBounds c) :=
  max c.packetCost (Forecast.lossCap b.Z)

def Plan.EnergyAt (u : Plan b μ K z) (R : ℝ) : Prop :=
  b.energyFactor * (Stage.count (width K) * total s.a R (s.trialU R) (s.trialH R))
    ≤ 3*u.ψ/4

theorem Plan.energy_at (u : Plan b μ K z) : ∀ᶠ R : ℝ in atTop, u.EnergyAt R := by
  have h := (s.trial_family.total_tendsto.const_mul (Stage.count (width K))).const_mul
    b.energyFactor
  rw [mul_zero,mul_zero] at h
  have hp := u.fits.uniform.radius.pos
  exact h.eventually_le_const (show 0 < 3*u.ψ/4 by positivity)

local notation "V₁" => s.trialU d.R
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R

theorem PacketShot.Valid.past_loss (h : x.Valid u B C e)
    (hw : d.AtPlan u B C) (hr : Clock.RetainedClock x.cl cl)
    (i : ℕ) (hi : i < cl.center M) :
    0 ≤ (x.pastData K).loss i ∧ (x.pastData K).loss i ≤
      c.packetCost * Stage.radius s.a d.R V₁ cl.short cl.long cl.out i := by
  have hi' : i < x.cl.N := hi.trans_eq (hr.center le_rfl).symm
  have hready : Ready s.a d.R (μ/4) V₁ x.cl.short x.cl.long K := by
    rw [x.short,x.long]
    exact hw.budget.ready
  have hrad : Stage.radius s.a d.R V₁ cl.short cl.long cl.out i =
      Stage.radius s.a d.R V₁ x.cl.short x.cl.long x.cl.out i := by
    rw [Stage.radius,Stage.radius,Waits.nodeGen_of_edge _ _ _ (cl.owner_mem i).1
      (cl.owner_mem i).2,Waits.nodeGen_of_edge _ _ _ (x.cl.owner_mem i).1
      (x.cl.owner_mem i).2,hr.owner hi']
  rw [hrad]
  exact h.agreement.one_loss (h.trials.scale x.t) (h.trials.window x.t)
    h.trials.ceiling hi' (stage_parameter_scale d.F PacketScale.beta_one d.inside
      hready s.cap c.ratio d.readings.cap d.readings.active (support M) x.cl.out i)

namespace PacketScale.PastData

theorem next_loss (h : d.Model u M g.state)
    (hs : cl.short = S₀) (hl : cl.long = H₁)
    (ho : Allowed cl.short cl.long (width K) cl.out)
    (i : ℕ) (hi : cl.center M ≤ i) (hi' : i < cl.N) :
    0 ≤ g.cost cl i ∧ g.cost cl i ≤
      Forecast.lossCap b.Z * Stage.radius s.a d.R V₁ cl.short cl.long cl.out i := by
  have hstep : i - cl.center M < cl.out M + 1 + Waits.incoming S₀ H₁ (M+1) := by
    have he := Waits.middle_succ cl.short cl.long cl.out M
    change cl.N = cl.center M +
      (cl.out M + 1 + Waits.incoming cl.short cl.long (M+1)) at he
    rw [hs,hl] at he
    omega
  rw [g.cost_new cl i hi,Stage.radius,Waits.nodeGen_of_edge _ _ _ hi hi']
  rw [hs,hl] at ho
  exact h.prediction.cost _ (mem_Icc.mpr (ho M)) _ hstep

theorem energy_near (h : d.Model u M g.state) (hw : d.AtPlan u B C)
    (hs : cl.short = S₀) (hl : cl.long = H₁)
    (ho : Allowed cl.short cl.long (width K) cl.out)
    (he : u.EnergyAt d.R)
    (hp : ∀ i < cl.center M, 0 ≤ g.loss i ∧ g.loss i ≤
      c.packetCost * Stage.radius s.a d.R V₁ cl.short cl.long cl.out i)
    (j : Fin (cl.N+1)) :
    |g.E cl j - 1001/2000| ≤ 3*u.ψ/4 := by
  have ht : Stage.Schedule s.a d.R V₁ cl.short cl.long := by
    rw [hs,hl]
    exact hw.budget.ready.toSchedule
  have hb (i : ℕ) (hi : i < j.val) :
      |g.cost cl i| ≤ b.energyFactor * Stage.radius s.a d.R V₁ cl.short cl.long cl.out i := by
    have hρ := (ht.radius_pos cl.out i).le
    rcases lt_or_ge i (cl.center M) with hi₀|hi₀
    · obtain ⟨h₀,h₁⟩ := hp i hi₀
      rw [g.cost_old cl i hi₀,abs_of_nonneg h₀]
      exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hρ)
    obtain ⟨h₀,h₁⟩ := next_loss h hs hl ho i hi₀ (by omega)
    rw [abs_of_nonneg h₀]
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hρ)
  have hsum := (abs_sum_le_sum_abs _ (range j.val)).trans
    (sum_le_sum (s := range j.val) fun i hi => hb i (mem_range.mp hi))
  have hcap := ht.sum_radius ho j.val
  rw [hl] at hcap
  have hfinal : ∑ i ∈ range j.val, Stage.radius s.a d.R V₁ cl.short cl.long cl.out i ≤
      Stage.count (width K) * total s.a d.R V₁ H₁ := by rw [hl]; exact hcap
  rw [← mul_sum] at hsum
  rw [E,energyUpdate,Extension.update,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact hsum.trans ((mul_le_mul_of_nonneg_left hfinal
    (c.packetCost_nonneg.trans (le_max_left ..))).trans he)

end PacketScale.PastData
end Damping.Clusters.Certified
