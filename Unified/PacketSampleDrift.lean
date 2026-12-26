module

public import Unified.PacketSampleArc
public import Weights.ClusterForecastSide
public import Damping.SpectralOldMoment
public import Damping.SparseBox
public import Damping.TransferRounding

@[expose] public section

/-!
# The corrected offset bound on every departure

The frequency constant comes from the actual central frequency
cap. It is independent of the propagation constants in the trial box.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Cascade.Factors Weights.Cluster
open Damping.Clusters.Narrow (centres)
open Damping.Transfer.Modal (relative decay relative_error)
open Damping.Waits (nodeGen_of_edge clock_le_err err_pos)

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β A L H : ℝ} {γ : ℝ → ℝ} {ω : Label → ℝ}
    {r : support M → ℝ} {U S W : ℕ → ℝ}
    {ν : ∀ l, Measure (Band (centres β γ ω (support M) l) (r l))}
    [∀ l, IsProbabilityMeasure (ν l)]
    (g : cl.PacketSystem (centres β γ ω (support M)) r ν)
variable {g} {X : Type*} [TopologicalSpace X] {z : X → cl.Path}
    {κ : X → ℕ → Packets (centres β γ ω (support M)) r → ℝ} {B C α : ℝ}
    {L₁ : ℕ → support M → ℝ} {K : ℕ}

open Damping.Waits (cutoff one_le_freq)
open Damping.Clusters.Narrow (tolerance_le_cutoff)

theorem Trials.sample_edge_drift (q : g.Trials z κ L₁ H B C)
    (x : X) (hz : cl.Matches (z x)) (hs : cl.Small α (z x))
    (hw : Ready a R α U cl.short cl.long K)
    (hf : Damping.Sparse.FrequencyBox a R β A L H ω γ U S W)
    (hα : α ≤ R) (hm : Loss.Moments a R α 2 cl.short)
    (hr : ∀ l : support M, r l = Damping.Waits.freq R a l.val.1)
    (e : Fin M) (i : cl.Time e) (hi : cl.stamp e i < cl.N)
    (hu : g.ρ (cl.stamp e i) ≤ 1) :
    let j := cl.stamp e i
    ∀ t ∈ Icc 0 g.T,
      |(reading ν (packetActive e) g.β (g.arc (z x) (κ x) j t)).1 -
        (g.sourceParams (z x) (κ x) e i).1| ≤
        driftPrice (Damping.Arcs.ceiling H) g.T A * g.ρ j := by
  have h := hf.boxes M e.val
  have hρ := ((q.scale x).unit _ hi).le
  intro j t ht
  rw [g.sourceParams_eq]
  refine q.sampled_drift x (A := packetActive e) (ε := fun l => cutoff α cl.short l.val.1)
    hi ?_ (zero_le_one.trans h.box) hρ hu ?_ ?_ ?_ ?_
    (fun l => cutoff_le_one hw.toSchedule hw.alpha _) ?_ ht
  · intro l
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (h.sign _ l.property)) hρ
  · intro l
    rw [hr]
    exact h.unit _
  · intro l
    rw [hr]
    exact (abs_of_pos (h.pos _ l.property)).trans_le (h.hi _ l.property)
  · intro l hl
    exact g.passive_small (κ x) hz hs e i (j := l) (mt mem_packetActive.mpr hl)
  · intro l
    rw [hr]
    exact tolerance_le_cutoff hw hα l.val
  simp_rw [hr]
  linarith only [passive_moment_bound hw.toSchedule hm (support M)]

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
