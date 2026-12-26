module

public import Weights.ClusterPrescribed
public import Weights.ClusterPhysical
public import Unified.RestoreOpening

@[expose] public section

/-!
# A continuous family of packet trials on the signed box

The clocks are chosen by the designated returns of the nominal
flights. The sharp signed input bound, the passage through zero
and the orientation of the arrival are all consequences of the same
choice of the scale.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock

open MeasureTheory Set Cascade Weights.Cluster Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (ups cutoff err)
open Damping.Transfer.Modal (relative)
open PacketSystem (Clearance)

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M} {b : c.Box}
  {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
  {a R α m T β H B C E ψ b₀ u m₀ L : ℝ} {k J : ℕ}
  {F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R a i.1)}
  {hb : 0 < β} {hβ : β ≤ 1} {hT : 0 ≤ T}
  {hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R a i.1)}
  {θ τ : ℕ → ℝ} {η : ℕ → Label → ℝ} {Y₀ : c.State}

theorem prepared
    (f : FrequencyBudget a R α m H T B C (ups γ R a m) c.short c.long k J)
    (ho : Allowed c.short c.long J c.out) (hN : 0 < c.N)
    (hθ : ∀ i ≤ c.N, |θ i| = 1)
    (hm : 1 ≤ m) (hMH : m ≤ H) (hHβ : 1 ≤ H*β)
    (hB : β + H + 1 ≤ B) (hTB : T ≤ B) (hMC : m + 4 ≤ C) (hHC : 2 * H ≤ C)
    (hcap : ∀ i, F.windows.hi i ≤ m * Damping.Waits.freq R a i.1)
    (hact : ∀ j i, i ∈ activeAt j → F.windows.hi i ≤ m * Damping.Waits.freq R a (j/4))
    (hq : Clearance H T β b₀ ψ m₀
      (fun j : support M => Damping.Waits.freq R a j.val.1)
      (fun j => cutoff α c.short j.val.1))
    (hs : c.Nominal β E b₀ H η θ (fun _ => T) τ (fun _ => u) (fun _ => m₀) Y₀)
    (hf : Damping.Sparse.FrequencyBox a R β m L H d γ (ups γ R a m) c.short c.long)
    (ha : ∀ n l, l ∈ activeAt n →
      |relative a R (n/4) d l - η n l| ≤ err (ups γ R a m) R a (n/4))
    (hE : 0 ≤ E) (hb₀ : 0 < b₀) (hH : 2 ≤ H)
    (hr : Damping.Arcs.Radius β E b₀ H T u m₀ ψ)
    (hψ : total a R (ups γ R a m) c.long ≤ ψ) (h₄ : Fourth a R α ψ c.short)
    (hanchor : b.Anchored)
    (hrad : ∀ v i, b.rad v i ≤ cutoff α c.short (c.slotLabel v).1)
    (hen : ∀ i, b.E₀ i + b.energyRad i ≤ H)
    (he : ∀ t : b.box, ∀ i < c.N, |c.energyAt t.val i - E| ≤ ψ)
    (hx : ∀ t : b.box, ∀ e (i : c.Time e), ‖t.val.1 e i - Y₀ e i‖ ≤ ψ) :
    let g := c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule
    ∃ stop, g.Trials (fun t : b.box => t.val) stop
        (stageWeight R a c.short c.long c.out (support M)) H B C ∧
      g.Stops (fun t : b.box => t.val) τ (fun _ => u) (fun _ => m₀) stop ∧
      (∀ t : b.box, ∀ i < c.N, b₀^2 / 2 ≤ c.margin β t.val i) ∧
      (∀ i < c.N, g.speed i * (3 * tolerance
        (Damping.Waits.freq R a (c.marked hN (i+1)).val.1)) ≤ m₀) := by
  intro g
  have hw (t : b.box) := f.window (F := F)
    (w := c.packetPath t.val (fun _ _ => 0)) (low := c.marked hN)
    (p := c.out) (N := c.N) hβ hd hm hMH hT hb hHβ hcap hact
    (fun i _ => energy_ceiling hen t i) (fun _ hi => c.marked_active hN hi)
    (fun _ hi j hp => box_passive hanchor hrad t hi j.property hp)
  obtain ⟨hg,hreserve,hv⟩ := g.prescribed hw hq hs hf ha
    (fun i _ => unit_abs (c := c) (hs := f.ready.toSchedule) i)
    (marked_parameters F hb hβ hT hd hN θ f.ready.toSchedule)
    hθ hE hb₀ hH hr hψ h₄ hanchor hrad
    (fun j => tolerance_le_cutoff f.ready f.exponent j.val) he hx
  obtain ⟨stop,hstop⟩ := hg.stops
  refine ⟨stop,?_,hstop,hreserve,hv⟩
  exact stage_trials (hb := hb) (hβ := hβ) (hT := hT) (hd := hd)
    (F := F) (θ := θ) (stop := stop) f ho hN hanchor hrad hen hθ hm hMH hHβ
    hB hTB hMC hHC hcap hact hreserve
    (hq.energy.trans (by linarith only [sq_nonneg b₀]))
    (hstop.clock continuous_subtypeVal) hstop.2.1 hstop.duration

end Kirchhoff.Unified.Stage.Restore.Clock
