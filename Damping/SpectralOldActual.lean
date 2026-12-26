module

public import Damping.SpectralOldPacket
public import Damping.SpectralOldStage

@[expose] public section

/-!
# Every old period of the actual spectral trial

A preceding matched solution supplies its physical coefficient,
its central values on the earlier edges, and its energy through
the shared middle. We compare every member of the trial box to
that preceding history, including a simultaneous bound on all
packet errors at the shared middle.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster Weights.Inverse
open Weights.Cluster.Extension (law base)
open Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (ups cutoff)

variable {σ σ₀ : Type} {p p₀ M N k i J₀ : ℕ} [NeZero p] [NeZero p₀]
  {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {cent d : Label → ℝ}
  {b R α m T β H B C E ψ b₀ u m₀ A J μ₀ : ℝ}
  {F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R b i.1)}
  {hb : 0 < β} {hβ : β ≤ 1} {hT : 0 ≤ T}
  {hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R b i.1)}
  {c : Clock σ p (M+1)} {c₀ : Clock σ₀ p₀ M}
  {θ θ₀ : ℕ → ℝ} {hN : 0 < c.N} {hN₀ : 0 < c₀.N}
  {hs₀ : Schedule b R (ups γ R b m) c₀.short c₀.long}
  {Y₀ : c.State} {Z₀ : c.SideValues} {E₀ : Energy c.N}
  {X₀ : Type*} [TopologicalSpace X₀] {z₀ : X₀ → c₀.Path}
  {κ₀ : X₀ → ℕ → partialCurves β γ d (fun j => Damping.Waits.freq R b j.1) (support M) → ℝ}
  {L₀ : ℕ → support M → ℝ}
  {B₀ Z : ℝ} {τ τ₀ : ℕ → ℝ}


open Kirchhoff.Gevrey.Averaging (Admissible)

set_option maxHeartbeats 650000 in
theorem stage_history
    (f : FrequencyBudget b R α m H T B C (ups γ R b m) c.short c.long k J₀)
    (h : RetainedClock c₀ c)
    (hθ : ∀ i ≤ c₀.N, θ₀ i = θ i) (hτ : ∀ i < c₀.N, τ₀ i = τ i)
    (hm : 1 ≤ m) (hMH : m ≤ H) (hJ : 0 ≤ J)
    (hcap : ∀ j, F.windows.hi j ≤ m * Damping.Waits.freq R b j.1)
    (hact : ∀ n j, j ∈ activeAt n → F.windows.hi j ≤ m * Damping.Waits.freq R b (n/4))
    (hq : Clearance H T β b₀ ψ m₀ (fun j : support M => Damping.Waits.freq R b j.val.1)
      (fun j => cutoff α c₀.short j.val.1))
    (hδ : 0 < b₀)
    (hp : PastBudget b R α H T C (oldRate β H T (b₀/2) m m₀ (energyCap b A μ₀) J)
      (ups γ R b m) c.short c.long k J₀)
    (ho : Allowed c.short c.long J₀ c.out)
    (q₀ : (c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀).Trials z₀ κ₀ L₀ H B₀ C)
    (s₀ : (c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀).Stops z₀ τ₀ (fun _ => u) (fun _ => m₀) κ₀)
    (x₀ : X₀)
    (hF : Damping.Arcs.ceiling H ≤ Z)
    (hD : ∀ i < c₀.N, Admissible Z
      ((c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀).phaseTime (z₀ x₀) (κ₀ x₀) i))
    (hmargin : ∀ i < c₀.N, b₀^2 / 2 ≤ c₀.margin β (z₀ x₀) i)
    (hpass : ∀ i < c₀.N, ∀ j : support M, j.val ∉ activeAt (c₀.owner i) →
      ‖c₀.read i j.val (z₀ x₀)‖ ≤ cutoff α c₀.short j.val.1)
    (hY : ∀ e : Fin (M+1), e.val < M → ∀ t j,
      Y₀ e t j = (c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀).pointAt
        (z₀ x₀) (κ₀ x₀) (c.label e t j) (c.stamp e t))
    (hZ : ∀ l : c.Slot, ∀ t : l.Local c.N, l.index t < c.center M →
      Z₀ l t = (c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀).pointAt
        (z₀ x₀) (κ₀ x₀) (c.slotLabel l) (l.index t))
    (hE : ∀ t : Fin (c.N+1), t.val ≤ c.center M → E₀ t = c₀.energyAt (z₀ x₀) t.val)
    {κ : (c.trial b R α μ₀ A J E (ups γ R b m) k Y₀ Z₀ E₀).box → ℕ →
      partialCurves β γ d (fun j => Damping.Waits.freq R b j.1) (support (M+1)) → ℝ}
    (q : (c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule).Trials
      (fun x : (c.trial b R α μ₀ A J E (ups γ R b m) k Y₀ Z₀ E₀).box => x.val) κ (stageWeight R b c.short c.long c.out (support (M+1))) H B C)
    (s : (c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule).Stops
      (fun x : (c.trial b R α μ₀ A J E (ups γ R b m) k Y₀ Z₀ E₀).box => x.val) τ (fun _ => u) (fun _ => m₀) κ) :
    let I := oldRate β H T (b₀/2) m m₀ (energyCap b A μ₀) J
    ∀ x : (c.trial b R α μ₀ A J E (ups γ R b m) k Y₀ Z₀ E₀).box,
      OldHistory (b := b) (R := R) (D := fun j => spectralParam β γ (d j)) (ν := F.windows.law (F.curve hβ hd))
      (c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀)
      (c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule)
      α (ups γ R b m) k (pastBound H T C I) Z I (z₀ x₀) x.val (κ₀ x₀) (κ x) := by
  intro I x
  refine history_of_steps (D := fun j => spectralParam β γ (d j)) (ν := F.windows.law (F.curve hβ hd))
    (R := R) (b := b) (E := energyCap b A μ₀) (J := J) (η := m)
    (a := c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule)
    (a₀ := c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀)
    q₀ q s₀ s x₀ x hτ h f.exponent (half_pos hδ) hp ho rfl hF hD ?_
  intro i hi
  have hread := trial_reading (A := A) (E := E) (μ := μ₀)
    (Y := Y₀) (Z := Z₀) (T := E₀) (z₀ := z₀ x₀)
    (g := c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀) (κ₀ := κ₀ x₀)
    h f.ready hJ hY hZ hE x hi (hpass i hi)
  exact stage_step (κ₀ := κ₀ x₀) (A := A) (μ₀ := μ₀) (hb := hb) (hβ := hβ) (hT := hT) (hd := hd)
    (hN := hN) (hN₀ := hN₀) (hs₀ := hs₀) (F := F) f h hθ hi hm hMH hcap hact hq
    (hmargin i hi) (hpass i hi) hread

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

