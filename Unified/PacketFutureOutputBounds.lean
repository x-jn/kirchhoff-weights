module

public import Unified.PacketPastDriftWindow
public import Unified.PacketBandsScale
public import Damping.SpectralPacketPast

@[expose] public section

/-!
# Numeric bounds for a physical packet comparison

The clearance controls the energy and the width of any one omitted
coordinate. The source bound uses the same patch for every edge.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Cascade
open Weights.Cluster (tolerance tolerance_pos tolerance_le_one energyFactor chartMoment)
open Finset

theorem Clearance.omitted {M : ℕ} {H T β b ψ m : ℝ} {r ε : support M → ℝ}
    (h : Clearance H T β b ψ m r ε) (hb : 0 < b) (j : support M) :
    tolerance (r j) ≤ b/2 := by
  have hc : 0 ≤ chartMoment H := by unfold chartMoment; positivity
  have hk : 1 ≤ energyFactor β H := by
    unfold energyFactor
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hc,abs_nonneg β])
      (by linarith only [hc])
  have ht := (tolerance_pos (r j)).le
  have hu : tolerance (r j) ^ 2 ≤ b ^ 2 / 4 := by
    rw [sq]
    exact (mul_le_of_le_one_right ht (tolerance_le_one _)).trans
      ((le_mul_of_one_le_left ht hk).trans
        ((mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => (tolerance_pos (r i)).le)
          (mem_univ j)) (zero_le_one.trans hk)).trans h.energy))
  exact (sq_le_sq₀ ht (half_pos hb).le).mp (hu.trans_eq (by ring))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Kirchhoff.Weights.Cluster (spectralParam tolerance timeUnit timeUnit_pos)
open Metric MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z} {cl : Clock Bool p M} {θ τ : ℕ → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)

theorem Plan.output_nominal (u : Plan b μ K z) (hτ : cl.Centers s.P (factors z) s.frame τ)
    (hθ : θ = fun _ => 1) :
    cl.Nominal β₁ E₁ s.d c.H (localFreq s.a 1 (18/5) (factors z)) θ (fun _ => c.T)
      τ (fun _ => c.d) (fun _ => c.v)
      (fun l i => EdgeTypes.signedPath s.P (factors z) s.frame (cl.m.kind l) i.val) := by
  obtain ⟨τ',hτ',hn⟩ := cl.selected_nominal (zero_lt_one.trans s.grows)
    u.band.chosen.2.2.2.1 (c.ideal u.band.chosen) c.aperture
  intro l i j hj
  dsimp only
  rw [hθ,(hτ l i j hj).trans (hτ' l i j hj).symm]
  exact hn l i j hj

theorem Plan.AtScale.output_source {R : ℝ} (h : u.AtScale R) (q : ℝ × ℝ)
    (hq : q ∈ closedBall (β₁,E₁) u.ν) :
    dist q (β₁,E₁) ≤ u.ψ ∧ 1 ≤ c.H*q.1 ∧ q.1 ≤ c.H := by
  have hgap := h.data.launch.gap.trans
    (openingGap_bound u.fits.uniform.radius.pos c.calibrated.room.bound.le).1
  have hδ : q ∈ closedBall (β₁,E₁) s.δ :=
    closedBall_subset_closedBall (u.inner.trans u.outer) hq
  have hpair : (q, (1 : Profile.Quad)) ∈ closedBall ((β₁,E₁),(1 : Profile.Quad)) s.δ := by
    rw [mem_closedBall,Prod.dist_eq,dist_self]
    exact max_le (mem_closedBall.mp hδ) c.calibrated.room.positive.le
  have hk := c.parameters 0 _ ⟨_,hpair,rfl⟩
  exact ⟨(mem_closedBall.mp hq).trans (by linarith only [hgap,u.fits.uniform.radius.pos]),
    hk.1,hk.2.1⟩

namespace PacketScale

variable {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ} {d : PacketScale s U w}

theorem AtPlan.output_window (h : d.AtPlan u B C)
    (hS : cl.short = s.trialS d.R) (hH : cl.long = s.trialH d.R) (n : ℕ) :
    (∀ k : support M, 0 ≤ (spectralParam β₁ γ (d.ω k.val)).2 *
      timeUnit s.a d.R cl.short cl.long cl.out n) ∧
    (∀ k : support M, 1 ≤ d.radius k.val) ∧
    (∀ k : support M, |d.ω k.val| ≤ s.A * d.radius k.val) ∧
    (∀ k : support M, tolerance (d.radius k.val) ≤ Waits.cutoff (μ/4) cl.short k.val.1) ∧
    (∀ k : support M, Waits.cutoff (μ/4) cl.short k.val.1 ≤ 1) ∧
    ∑ k : support M, d.radius k.val * Waits.cutoff (μ/4) cl.short k.val.1 ≤ 1 := by
  have hr := h.budget.ready
  have hm := h.hw.moments
  rw [← hS,← hH] at hr
  rw [← hS] at hm
  have hf := (h.hw.frequencies d.ω h.hω).boxes M 0
  refine ⟨?_,fun _ => Waits.one_le_freq hr.scale hr.growth.le _,?_,
    fun k => Narrow.tolerance_le_cutoff hr h.budget.exponent k.val,
    fun _ => cutoff_le_one hr.toSchedule hr.alpha _,
    hm.packet_one u.secondary.scale hr.toSchedule (support M)⟩
  · intro k
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (hf.sign _ k.property)) (timeUnit_pos hr.toSchedule _ _).le
  intro k
  exact (abs_of_pos (hf.pos _ k.property)).trans_le (hf.hi _ k.property)

end PacketScale
end Damping.Clusters.Certified
