module

public import Damping.SpectralPacketCentral
public import Unified.PacketBandsPrefix

@[expose] public section

/-!
# Reducing one scale to a sequence of finite shots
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

open Filter

/-- All finite stages at the same physical scale. -/
def Plan.Shoots (u : Plan b μ K z) (U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (w : Y → ℝ)
    (B C R : ℝ) : Prop :=
  ∀ d : PacketScale s U w, d.R = R → d.AtPlan u B C →
    ∀ M : ℕ, 0 < M → ∃ (e : ℕ → ℕ) (x : PacketShot d c p M),
      (∀ j, e j ≤ width K) ∧ x.Valid u B C e ∧ x.cl.Prepared μ x.path

theorem Plan.Realizes.of_shots
    (hB : 1/2000 + c.H + 1 ≤ B) (hT : c.T ≤ B) (hA : s.A+4 ≤ C) (hH : 2*c.H ≤ C)
    (h : ∀ᶠ R : ℝ in atTop, u.Shoots U w B C R) :
    u.Realizes U w := by
  refine ⟨B,C,hB,hT,hA,hH,?_⟩
  filter_upwards [h] with R hr d hd hw
  exact hw.central_family (hr d hd hw)

end Damping.Clusters.Certified
