module

public import Unified.PacketBandsScale
public import Unified.PacketForecastFrame

@[expose] public section

/-!
# The recentered measure at every label

The forecast and the old coupled system read exactly the same law.
The signed fibre estimate handles the whole ambient ball. Positivity
holds almost everywhere because this law comes from the graph.
-/

noncomputable section
namespace Damping.Clusters.Certified

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Unified Kirchhoff.Unified.Stage
open Kirchhoff.Weights.Coupled (Param factors)
open Kirchhoff.Weights.Phase (width)
open Kirchhoff.Weights.Cluster (Band spectralParam)
open Kirchhoff.Unified.Stage.Restore
open MeasureTheory

variable {γ φ : ℝ → ℝ} {s : Certified γ φ} {c : ClockBounds s}
    {b : BandBounds c} {μ B C : ℝ} {p K M : ℕ} [NeZero p] {z : Param p}
    {u : Plan b μ K z}
    {Y E : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {w : Y → ℝ}

local notation "β₁" => (1/2000 : ℝ)
local notation "E₁" => (1001/2000 : ℝ)

namespace PacketScale
variable (d : PacketScale s U w)

abbrev points (i : Label) := spectralParam β₁ γ (d.ω i)

abbrev law (i : Label) : Measure (Band (d.points i) (d.radius i)) :=
  d.F.windows.law (d.F.curve beta_one d.inside) i

def forecast (K M : ℕ) : Forecast.Packet.Scale d.points d.radius :=
  @Forecast.Packet.edge d.points d.radius s.a d.R β₁ K M d.law (fun _ => inferInstance)

theorem forecast_frame (K M : ℕ) :
    Forecast.Packet.Frame (d.forecast K M) s.a d.R β₁ K M d.ω γ :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem forecast_nonneg (K M : ℕ) (i : Label) :
    ∀ᵐ q ∂(d.forecast K M).ν i, 0 ≤ q.val.2 :=
  d.F.damping_ae beta_one d.inside i

variable {d}

theorem AtPlan.edgeBox (h : d.AtPlan u B C) (M : ℕ) :
    Forecast.EdgeBox s.a d.R β₁ s.A s.L c.H
      (s.trialU d.R) (s.trialS d.R) (s.trialH d.R) d.ω γ M :=
  (h.hw.frequencies d.ω h.hω).boxes (M+1) M

end PacketScale
end Damping.Clusters.Certified
