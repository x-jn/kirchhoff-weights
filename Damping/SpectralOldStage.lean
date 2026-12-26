module

public import Damping.SpectralOldClose
public import Damping.SpectralOldReading
public import Unified.StageOldData
public import Weights.ClusterClearance

@[expose] public section

/-!
# The common physical flight read from the two adjacent trial boxes

All constants are chosen on the common schedule. The time unit,
damping and reference parameters are evaluated at the physical
window of the actual frequency.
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
  {z₀ : c₀.Path}
  {κ₀ : ℕ → partialCurves β γ d (fun j => Damping.Waits.freq R b j.1) (support M) → ℝ}

theorem marked_rates (F : Narrow Label U ω γ cent (fun i => Damping.Waits.freq R b i.1))
    (h : Schedule b R (ups γ R b m) c.short c.long)
    (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
    (hd : ∀ i, d i ∈ phaseWindow γ (cent i) (Damping.Waits.freq R b i.1))
    (hact : ∀ n j, j ∈ activeAt n →
      F.windows.hi j ≤ m * Damping.Waits.freq R b (n/4))
    (hN : 0 < c.N) (θ : ℕ → ℝ) (hi : i < c.N) :
    let a := c.stageSystem F hb hβ hT hd hN θ h
    let j := (c.marked hN (i+1)).val
    0 ≤ (spectralParam β γ (d j)).2 * a.ρ i ∧ |a.speed i| ≤ m := by
  intro a j
  have hj : j ∈ activeAt (c.owner i) := by
    rw [show j = c.omitted (i+1) from c.marked_val hN hi]
    exact (c.omitted_support hi).2
  have hv := F.reference_bounds hd j (hact _ _ hj)
  have hρ := timeUnit_pos h c.out i
  constructor
  · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hv.2.2.1) hρ.le
  change |d j * timeUnit b R c.short c.long c.out i| ≤ m
  rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans hv.1) hρ.le),timeUnit_edge,
    ← div_eq_mul_inv,div_le_iff₀ (Damping.Waits.freq_pos h.rpos h.apos _)]
  exact hv.2.1

set_option maxHeartbeats 650000 in
theorem stage_step
    (f : FrequencyBudget b R α m H T B C (ups γ R b m) c.short c.long k J₀)
    (h : RetainedClock c₀ c)
    (hθ : ∀ i ≤ c₀.N, θ₀ i = θ i) (hi : i < c₀.N)
    (hm : 1 ≤ m) (hMH : m ≤ H)
    (hcap : ∀ j, F.windows.hi j ≤ m * Damping.Waits.freq R b j.1)
    (hact : ∀ n j, j ∈ activeAt n → F.windows.hi j ≤ m * Damping.Waits.freq R b (n/4))
    (hq : Clearance H T β b₀ ψ m₀ (fun j : support M => Damping.Waits.freq R b j.val.1)
      (fun j => cutoff α c₀.short j.val.1))
    (hmargin : b₀^2 / 2 ≤ c₀.margin β z₀ i)
    (hpass : ∀ j : support M, j.val ∉ activeAt (c₀.owner i) →
      ‖c₀.read i j.val z₀‖ ≤ cutoff α c₀.short j.val.1)
    {z : c.Path}
    (hread : Reading c₀ c (activeSet c i) α (energyCap b A μ₀) J
      (c.trialWeight b R α (ups γ R b m) k i) z₀ z i) :
    OldStep (D := fun j => spectralParam β γ (d j)) (ν := F.windows.law (F.curve hβ hd))
      (c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀)
      (c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule)
      (activeSet c i) (stageWeight R b c.short c.long c.out (support (M+1)) i)
      H α (energyCap b A μ₀) J (c.trialWeight b R α (ups γ R b m) k i)
      (b₀/2) m (Stage.radius b R (ups γ R b m) c.short c.long c.out i) z₀ z κ₀ i := by
  let a₀ := c₀.stageSystem F hb hβ hT hd hN₀ θ₀ hs₀
  let a := c.stageSystem F hb hβ hT hd hN θ f.ready.toSchedule
  let D := fun j => spectralParam β γ (d j)
  let r := fun j : Label => Damping.Waits.freq R b j.1
  let ν := F.windows.law (F.curve hβ hd)
  have u : CommonFlight (D := D) (r := r) (ν := ν) a₀ a i :=
    h.common (D := D) (r := r) (ν := ν) (b := b) (R := R) hi rfl rfl rfl rfl hθ
  have hn := hi.trans_le h.le
  have hu := c.omitted_support hn
  have hv := marked_rates F f.ready.toSchedule hb hβ hT hd hact hN θ hn
  refine ⟨u,hread,card_activeSet c i,?_,?_,?_,?_,?_,?_,hv.1,hv.2⟩
  · rw [mem_activeSet,c.marked_val hN hn.le]
    exact hu.1
  · rw [mem_activeSet,c.marked_val hN hn]
    exact hu.2
  · intro j
    exact (edgeWeight_le f.ready.scale f.ready.growth.le _ j.val).2
  · exact stage_parameter_scale F hβ hd f.ready hm hMH hcap hact _ _ i
  · have he := hq.energy
    refine le_trans ?_ hmargin
    change (b₀/2)^2 + energyFactor β H *
      (∑ j : support M, tolerance (Damping.Waits.freq R b j.val.1)) ≤ b₀^2/2
    linarith only [he]
  · exact h.old_small (D := D) (r := r) (ν := ν) f u z₀ κ₀ hpass

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

