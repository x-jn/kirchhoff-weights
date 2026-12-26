module

public import Damping.SpectralPacketSplice
public import Unified.PacketForecastPast

@[expose] public section

/-!
# The old packet at the joining middle

Only labels retained by the forecast need their old value at equality.
The first step uses a zero packet and the original energy.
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

namespace PacketScale.PastData

def empty (d : PacketScale s U w) (K : ℕ) : PastData d K 0 :=
  ⟨0,0,0,⟨0,1001/2000⟩⟩

variable {g : PastData d K M} {cl : Clock Bool p (M+1)}

structure Aligned (g : PastData d K M) (cl : Clock Bool p (M+1)) : Prop where
  balance : g.state.energy = Extension.update (1001/2000) g.loss (cl.center M)
  retained : ∀ i ∈ Forecast.oldLabels K M,
    retainedPoint (d.forecast K M) g.state i = g.X i (cl.center M)

omit [NeZero p] in
theorem empty_aligned (cl : Clock Bool p (0+1)) :
    (empty d K).Aligned cl := by
  constructor
  · rw [cl.center_zero,Extension.update_zero]
    rfl
  simp

theorem Aligned.Z_retained (h : g.Aligned cl)
    (l : cl.Slot) (j : l.Local cl.N) (hj : l.index j ≤ cl.center M)
    (hi : (cl.slotLabel l).1 + K + 3 ≤ M/4) :
    g.Z cl l j = g.X (cl.slotLabel l) (l.index j) := by
  rcases hj.eq_or_lt with he|hl
  · rw [g.Z_new cl l j he.ge,he,Nat.sub_self,path,Forecast.Packet.trajectory_zero]
    exact h.retained _ (Forecast.mem_old.mpr hi)
  exact g.Z_old cl l j hl

end PacketScale.PastData

namespace PacketShot

variable {c : ClockBounds s} {b : BandBounds c} {μ B C : ℝ} {z : Param p}
    {u : Plan b μ K z} {e : ℕ → ℕ} {cl : Clock Bool p (M+1)}
    {x : PacketShot d c p M}

def pastData (x : PacketShot d c p M) (K : ℕ) : PacketScale.PastData d K M :=
  ⟨x.point,x.g.cost x.path x.κ,x.g.edgeReading x.path x.κ,x.terminal K⟩

theorem Valid.energy_update (h : x.Valid u B C e) (i : ℕ) (hi : i ≤ x.cl.N) :
    x.cl.energyAt x.path i = Extension.update (1001/2000) (x.g.cost x.path x.κ) i := by
  rw [← h.initial_state]
  exact x.g.pointAt_update x.path x.κ h.agreement hi

theorem Valid.E_history (h : x.Valid u B C e) (hr : Clock.RetainedClock x.cl cl)
    (i : Fin (cl.N+1)) (hi : i.val ≤ cl.center M) :
    (x.pastData K).E cl i = x.cl.energyAt x.path i.val := by
  rw [(x.pastData K).E_old cl i hi]
  exact (h.energy_update _ (hi.trans_eq (hr.center le_rfl).symm)).symm

theorem Valid.aligned (h : x.Valid u B C e) (hr : Clock.RetainedClock x.cl cl) :
    (x.pastData K).Aligned cl := by
  constructor
  · rw [← hr.center le_rfl]
    exact h.energy_update _ le_rfl
  intro i hi
  have hsub : (d.forecast K M).old ⊆ support M :=
    fun _ hj => (Finset.mem_sdiff.mp (Forecast.old_passive K M hj)).1
  rw [← hr.center le_rfl]
  refine (initial_point hsub hi (x.g.arc x.path x.κ x.cl.N 0)
    (x.cl.energyAt x.path x.cl.N)).trans ?_
  rw [x.forecast_central]
  exact (x.g.pointAt_mem x.path x.κ ⟨i,hsub hi⟩ x.cl.N).symm

end PacketShot
end Damping.Clusters.Certified
