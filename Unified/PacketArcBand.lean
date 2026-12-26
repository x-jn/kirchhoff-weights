module

public import Unified.PacketBandsScale
public import Unified.PacketSampleRates
public import Weights.ClusterPhysical

@[expose] public section

/-!
# Physical angular velocity and decay on an arbitrary marked edge
-/

noncomputable section
namespace Damping.Clusters.Certified.PacketScale

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Factors Set
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Unified Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}
    {d : PacketScale s U w} {cl : Clock Bool p M} {θ : ℕ → ℝ}
    {hN : 0 < cl.N} {hs : Schedule s.a d.R (s.trialU d.R) cl.short cl.long}

theorem AtPlan.output_rates (h : d.AtPlan u B C)
    (hS : cl.short = s.trialS d.R) (hH : cl.long = s.trialH d.R)
    (e : Fin M) (i j : cl.Time e) (hj : j.val = i.val+1) :
    let g := d.system c cl hN θ hs
    let n := cl.stamp e i
    let ε := Stage.radius s.a d.R (s.trialU d.R) cl.short cl.long cl.out n
    (∀ k ∈ activeAt e.val, |g.labelRate n k| ≤ c.H) ∧
    (∀ k ∈ activeAt e.val, g.labelDrag n k ∈ Icc 0 c.H) ∧
    (∀ k ∈ activeAt e.val, |g.labelRate n k - localFreq s.a 1 (18/5) (factors z) e.val k| ≤ ε) ∧
    (∀ k ∈ activeAt e.val, g.labelDrag n k ≤ ε) ∧ |g.ρ n| ≤ 1 ∧ g.ρ n ≤ ε := by
  intro g n ε
  have hf : Sparse.FrequencyBox s.a d.R (1/2000) s.A s.L c.H d.ω γ
      (s.trialU d.R) cl.short cl.long := by
    rw [hS,hH]
    exact h.hw.frequencies d.ω h.hω
  have hb (k) (hk : k ∈ activeAt e.val) := g.sample_bounds rfl hf h.hω e hj hk
  exact ⟨fun k hk => (hb k hk).1,fun k hk => (hb k hk).2.1,
    fun k hk => (hb k hk).2.2.1,fun k hk => (hb k hk).2.2.2,
    Clock.unit_abs (c := cl) (hs := hs) n,Waits.clock_le_err hs.rpos hs.growth hs.one _⟩

end Damping.Clusters.Certified.PacketScale
