module

public import Weights.ClusterConsumption

@[expose] public section

/-!
# Uniform packet budgets on a waiting schedule

All frequency thresholds are imposed before choosing a finite set of
labels, the outgoing counts, or the central path. The local smallness
condition follows from the passive cutoff on every finite set.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Filter Kirchhoff.Cascade Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (freq ups middle cutoff)
open Kirchhoff.Unified.Stage (Ready Allowed total)

variable {a R α M H T B C β : ℝ} {S W Z : ℕ → ℝ} {p : ℕ → ℕ} {k J N : ℕ}

/-- Numerical thresholds used on every finite prefix at the chosen scale. -/
structure FrequencyBudget (a R α M H T B C : ℝ) (Z S W : ℕ → ℝ) (k J : ℕ) : Prop where
  ready : Ready a R α Z S W k
  cap : M ≤ R
  exponent : α ≤ R
  width : 14 * C ≤ R
  clock : 2 * B ^ 2 * (Unified.Stage.count J * total a R Z W) ≤ 1
  initial : ∀ I : Finset Label, ∀ m : ℕ, ∀ z : I → Pair,
    (∀ i : I, i.val ∉ activeAt m → ‖z i‖ ≤ cutoff α S i.val.1) →
    Damping.Arcs.boost H T * (Damping.Arcs.ceiling H *
      (4 * initialBudget (fun j : I => edgeWeight R a m j.val)
        (fun j => tolerance (freq R a j.val.1)) z)) ≤ 1

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {c d : Label → ℝ}
  {F : Narrow Label U ω γ c (fun i => freq R a i.1)}
  {hβ : β ≤ 1} {hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1)}
  {K : Finset Label} {low : ℕ → K} {θ : ℕ → ℝ}
  {w : Candidate (centres β γ d K) (fun i => freq R a i.val.1)}

theorem FrequencyBudget.window
    (f : FrequencyBudget a R α M H T B C (ups γ R a M) S W k J)
    (hβ : β ≤ 1) (hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1))
    (hM : 1 ≤ M) (hMH : M ≤ H) (hT : 0 ≤ T) (hb : 0 < β) (hHβ : 1 ≤ H*β)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * freq R a (m/4))
    (he : ∀ i < N, w.value i ≤ H)
    (hl : ∀ i < N, (low i).val ∈ activeAt (wholeEdge S W p i))
    (hz : ∀ i < N, ∀ j : K, j.val ∉ activeAt (wholeEdge S W p i) →
      ‖w.base i j‖ ≤ cutoff α S j.val.1) :
    w.Window (ν := F.truncatedLaw hβ hd K) (β := β) (T := T)
      (ρ := timeUnit a R S W p) low N H (stageWeight R a S W p K) := by
  have hs := f.ready
  refine ⟨?_,fun i _ j => (edgeWeight_le hs.scale hs.growth.le (wholeEdge S W p i) j.val).1,
    fun i hi => edgeWeight_active (hl i hi),he,?_⟩
  · intro i _
    rw [timeUnit_edge]
    exact F.edgeProfile hβ hd hs.scale hs.growth.le f.cap (hM.trans hMH) hMH hT hb hHβ
      hcap hact K (wholeEdge S W p i)
  intro i hi
  exact f.initial K (wholeEdge S W p i) (w.base i) (hz i hi)

variable {hb : 0 ≤ β} {hT : 0 ≤ T}
  {hp : ∀ i, dissipative (F.truncatedLaw hβ hd K)
    (phase (centres β γ d K) (fun j => freq R a j.val.1) (timeUnit a R S W p i))}

theorem FrequencyBudget.scale
    (f : FrequencyBudget a R α M H T B C (ups γ R a M) S W k J)
    (u : w.Agreement (ν := F.truncatedLaw hβ hd K) (ρ := timeUnit a R S W p)
      hb hp hT low θ N)
    (v : w.Window (ν := F.truncatedLaw hβ hd K) (β := β) (T := T)
      (ρ := timeUnit a R S W p) low N H (stageWeight R a S W p K))
    (hN : 0 < N) (ho : Allowed S W J p) (hM : 1 ≤ M)
    (hMC : M + 4 ≤ C) (hHC : 2 * H ≤ C) (hB : 1 ≤ B) (hTB : T ≤ B)
    (hcap : ∀ i, F.windows.hi i ≤ M * freq R a i.1) :
    w.Scale (ν := F.truncatedLaw hβ hd K) (β := β) (T := T) (ρ := timeUnit a R S W p)
      low θ N B C := by
  refine stage_scale (ν := F.truncatedLaw hβ hd K) (β := β) (w := w) (low := low)
    (θ := θ) (p := p) (C := C) f.ready.toSchedule ho f.clock hB hTB ?_ ?_ ?_ ?_ N
  · linarith only [hM,hMC]
  · exact fun j => wide f.ready.scale f.ready.growth.le f.width j.val
  · exact fun j => F.parameter_bound hβ hd f.ready hM hMC hcap j.val
  · exact fun j => (u.seed_amplitude v hN j).trans hHC

end Kirchhoff.Weights.Cluster
