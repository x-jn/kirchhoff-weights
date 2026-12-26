module

public import Unified.TrialPlan
public import Unified.ForecastSigned

@[expose] public section

/-!
# Accuracy budget for a solution of the packet return equations

The output cost and drift bound are fixed before the trial radius.
For any subsequent coarse radius the same constants work at all
sufficiently large scales.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Inverse (BandEstimate)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Unified.Stage.Bootstrap (Bounds jumpFactor tight coarse tolerance)
open Filter Metric

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ A V R : ℝ} {p K : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)

structure TightPlan (s : Certified γ φ) (μ : ℝ) (z : Param p) (A V : ℝ) where
  ρ : ℝ
  H : ℝ
  angle : ℝ
  C : ℝ
  B : ℝ
  plan : ActivePlan s.P s.M.B (factors z) s.frame μ s.J 1 ρ H angle C
  bounds : Bounds (μ/4) H B s.J V (jumpFactor (β₁+1) H)
  cost : A ≤ B

theorem Selected.tight_plan (h : s.Selected μ K z) (_hμ : 0 < μ) (V : ℝ)
    (hA : 0 ≤ A) : Nonempty (s.TightPlan μ z A V) := by
  obtain ⟨_,_,_,hc,hi,_⟩ := h
  obtain ⟨ρ,H,θ,C,hp⟩ := active_plan hc hi zero_lt_one s.J
  let B := max A (Real.exp (μ/4) * s.J * V)
  refine ⟨⟨ρ,H,θ,C,B,hp,?_,le_max_left ..⟩⟩
  exact ⟨s.room.toSectionRoom.toJointRoom.toRoom.bound.le,
    by unfold jumpFactor; positivity, hp.lipschitz, hA.trans (le_max_left ..), le_max_right ..⟩

namespace TightPlan

variable (t : s.TightPlan μ z A V)

def bound := tight t.C t.H t.B

theorem one : 1 ≤ t.bound := Bootstrap.one_le_tight t.plan.constant t.bounds.one t.bounds.bound

abbrev rough (u : Plan b μ K z) := coarse s.a μ u.κ.leading u.D u.q.J s.J

theorem rough_ge (u : Plan b μ K z) : u.D ≤ rough u :=
  Bootstrap.coarse_ge (zero_lt_one.trans s.grows) u.band.positive u.κ.leading_nonneg
    u.q.hJ s.room.toSectionRoom.toJointRoom.toRoom.bound.le u.D

theorem rough_pos (u : Plan b μ K z) : 0 < rough u :=
  zero_lt_one.trans_le (u.accuracy.trans (rough_ge u))

def near (u : Plan b μ K z) := min (u.ν/2) (tolerance t.ρ t.H s.J (rough u))

theorem near_pos (u : Plan b μ K z) : 0 < t.near u :=
  lt_min (half_pos u.fits.budget.inside)
    (Bootstrap.tolerance_pos t.plan.neighborhood t.bounds.one t.bounds.lipschitz (rough_pos u))

structure AtScale (u : Plan b μ K z) (R : ℝ) : Prop where
  accuracy : t.bound ≤ u.D
  angle : u.θ ≤ t.angle
  scale : Bootstrap.Scale s.a R (μ/4) μ s.J (jumpFactor (β₁+1) t.H) (rough u)
    (s.trialU R) (s.trialS R) (s.trialH R)
  small : ∀ out j, Stage.radius s.a R (s.trialU R) (s.trialS R) (s.trialH R) out j *
    rough u ≤ tolerance t.ρ t.H s.J (rough u)
  inverse : ∀ (W : ℕ) (out : ℕ → ℕ), Allowed (s.trialS R) (s.trialH R) W out → ∀ M : ℕ,
    let n := signedLayout p (tags (signs s.P)) (M+1) (s.trialS R) (s.trialH R) out
    BandEstimate n I (EdgeTypes.derivatives s.P (factors z) s.frame)
      (periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B false)
      (periodTable β₁ E₁ s.a 1 (18/5) (factors z) s.M.y s.M.B true)
      s.a (μ/4) t.angle t.C

theorem at_scale (hD : t.bound ≤ u.D) (hk : u.θ ≤ t.angle) :
    ∀ᶠ R : ℝ in atTop, t.AtScale u R := by
  have hμ := u.band.positive
  have hα : 0 < μ/4 := by positivity
  have ht := Bootstrap.tolerance_pos t.plan.neighborhood t.bounds.one t.bounds.lipschitz
    (rough_pos u)
  have hs := s.trial_family.total_tendsto.mul_const (rough u)
  rw [zero_mul] at hs
  filter_upwards [Bootstrap.scales s.trial_family hα (show μ/4 < μ by linarith)
    t.bounds.lipschitz t.bounds.jump (rough u),hs.eventually_le_const ht,
    t.plan.inverse s.trial_family] with R h hu hi
  exact ⟨hD,hk,h,fun _ _ =>
    (mul_le_mul_of_nonneg_right (h.err_le _) (rough_pos u).le).trans hu,hi⟩

end TightPlan
end Damping.Clusters.Certified
