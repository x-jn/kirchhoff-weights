module

public import Unified.PacketBandsShot
public import Unified.PacketSampleSource
public import Unified.RetimingClock
public import Damping.SpectralOldPrefix

@[expose] public section

/-!
# The preceding packet and the common signed prefix

The old frequency labels retain their physical centres, including
the velocity omitted from the marked chart. Reindexing the old
part of the new clock does not alter these physical observations.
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

namespace PacketShot

variable {d : PacketScale s U w} {x : PacketShot d c p M} {e f : ℕ → ℕ}
    {cl : Clock Bool p (M+1)} {out : ℕ → ℕ}

local notation "β₁" => (1/2000 : ℝ)
local notation "S₀" => s.trialS d.R
local notation "H₁" => s.trialH d.R
local notation "cl₀" => signedClock s.P p (M+1) S₀ H₁ out

theorem Valid.matches_path (h : x.Valid u B C e) : x.cl.Matches x.path :=
  x.cl.matches_box h.anchored x.t

theorem Valid.initial_state (h : x.Valid u B C e) : x.cl.energyAt x.path 0 = 1001/2000 := by
  rw [x.cl.energyAt_eq x.path (Nat.zero_le _)]
  exact x.t.property.2.2.2.2.trans h.initial

theorem Valid.table (h : x.Valid u B C e) :
    x.transfer = Damping.Clusters.Transfer.table s.a d.R β₁ γ d.ω S₀ H₁
      (Weights.Phase.outgoing S₀ H₁ e) (Weights.Phase.middle S₀ H₁ e M) x.periods := by
  rw [transfer,Clock.PacketSystem.external,Clock.N,Clock.center,
    x.short,x.long,← h.outgoing]
  rfl

theorem Valid.retained (h : x.Valid u B C e)
    (hc : cl = cl₀) (ho : Weights.Phase.outgoing S₀ H₁ f = out)
    (he : ∀ j < M, f j = e j) : Clock.RetainedClock x.cl cl := by
  subst cl
  refine ⟨Nat.le_succ _, x.short, x.long, ?_⟩
  intro j hj
  change x.cl.out j = out j
  rw [← h.outgoing,← ho,Weights.Phase.outgoing,Weights.Phase.outgoing,he j hj]

theorem Valid.retiming (h : x.Valid u B C e)
    (hc : cl = cl₀) (ho : Weights.Phase.outgoing S₀ H₁ f = out)
    (he : ∀ j < M, f j = e j) : Clock.Retiming x.cl cl.before := by
  have hr := h.retained hc ho he
  exact ⟨(congrArg Clock.tag x.fixed).trans (congrArg Clock.tag hc).symm,
    hr.short,hr.long,hr.out⟩

theorem Valid.passive (h : x.Valid u B C e)
    (i : ℕ) (hi : i < x.cl.N) (j : support M)
    (hj : j.val ∉ activeAt (x.cl.owner i)) :
    ‖x.cl.read i j.val x.path‖ ≤ Waits.cutoff (μ/4) x.cl.short j.val.1 :=
  Clock.box_passive h.anchored h.radius x.t hi j.property hj

theorem Valid.passive_at (h : x.Valid u B C e) (l : Fin M) (i : x.cl.Time l)
    (j : support M) (hj : j ∉ Clock.packetActive l) :
    ‖x.cl.read (x.cl.stamp l i) j.val x.path‖ ≤ Waits.cutoff (μ/4) x.cl.short j.val.1 := by
  have hp : j.val ∈ Restore.passive M l.val :=
    Finset.mem_sdiff.mpr ⟨j.property,fun hm => hj (Clock.mem_packetActive.mpr hm)⟩
  obtain ⟨a,v,ha,hv⟩ := x.cl.passive_at l i hp
  rw [← ha,← hv,x.cl.read_passive h.matches_path]
  exact (x.t.property.2.2.1.1 a v).trans (h.radius a v)

end PacketShot
end Damping.Clusters.Certified

