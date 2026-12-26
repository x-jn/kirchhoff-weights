module

public import Weights.ClusterCentralPrefix
public import Weights.ClusterWindows
public import Damping.SpectralConstruction

@[expose] public section

/-!
# From central prefixes to the spectral prefix family

The physical curve, real-time clock, initial uniformity of each
packet and terminal lower energy bound are consequences of the
central equations. The clock lower bound is uniform over all choices
of the outgoing counts.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Filter Kirchhoff.Cascade Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (ups middle middle_strictMono cutoff)
open Kirchhoff.Unified.Stage (total)
open Damping.Arcs (factor)

variable {a R α M E t H T β B C : ℝ} {S W : ℕ → ℝ} {k J N : ℕ}
  {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {c d : Label → ℝ}
  {F : Narrow Label U ω γ c (fun i => Damping.Waits.freq R a i.1)}
  {hb : 0 < β} {hβ : β ≤ 1} {hT : 0 ≤ T}
  {hd : ∀ i, d i ∈ phaseWindow γ (c i) (Damping.Waits.freq R a i.1)}

def passiveFactor (H T : ℝ) := factor (Damping.Arcs.ceiling H) T + 1

theorem FrequencyBudget.prefix
    (f : FrequencyBudget a R α M H T B C (ups γ R a M) S W k J)
    (v : CentralPrefix N J t E α f.ready.toSchedule F hb hβ hT hd)
    (hN : 0 < N) (hM : 1 ≤ M) (hMH : M ≤ H) (hEH : E ≤ H) (hHβ : 1 ≤ H*β)
    (hB : β + H + 1 ≤ B) (hTB : T ≤ B) (hMC : M + 4 ≤ C) (hHC : 2 * H ≤ C)
    (hcap : ∀ i, F.windows.hi i ≤ M * Damping.Waits.freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * Damping.Waits.freq R a (m/4)) :
    ∃ P : F.Prefix hβ hd E (totalLossFactor H T J * total a R (ups γ R a M) W)
      1 (edgeLower R a t) (Unified.Join.envelope (passiveFactor H T) α S) N,
      P.I = v.K ∧ ∀ i (hi : i ∈ P.I) (hk : i ∈ v.K),
        P.initialPair ⟨i,hi⟩ = v.nodes.seed (F.truncatedLaw hβ hd v.K) β v.low v.θ ⟨i,hk⟩ := by
  have hn : 0 < middle S W v.p N := by
    simpa only [show middle S W v.p 0 = 0 by simp [middle,Damping.Waits.nodeStart]] using
      middle_strictMono S W v.p hN
  have m := f.window (F := F) (w := v.nodes) (low := v.low) (p := v.p)
    (N := middle S W v.p N) hβ hd hM hMH hT hb hHβ hcap hact
    (fun i hi => (v.value_le i hi.le).trans hEH) v.active v.passive
  have s := f.scale v.agreement m hn v.allowed hM hMC hHC
    (by linarith only [hM,hMH,hb,hB]) hTB hcap
  have hterminal := v.agreement.terminal_energy s m hB ((zero_le_one.trans hM).trans hMH)
    (fun i _ => stage_parameter_scale F hβ hd f.ready hM hMH hcap hact v.K v.p i)
    (f.ready.sum_radius v.allowed _)
  rw [v.initial] at hterminal
  refine prefix_of_agreement (e := fun i => cutoff α S i.1) (χ := middle S W v.p)
    v.agreement s m hN (middle_strictMono _ _ _) (by simp [middle,Damping.Waits.nodeStart])
    hB ?_ v.initial ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => edgeLower_le (p := v.p) (m := i)
      (D := v.nodes.duration hb.le
        (fun j => F.dissipative_truncated hβ hd v.K (timeUnit_pos f.ready.toSchedule v.p j).le)
        hT v.low v.θ) f.ready.toSchedule (v.first i hi)
  · rw [totalLossFactor,mul_assoc (4 * Damping.Arcs.ceiling H * T)]
    exact hterminal
  · intro j hj i hi hi'
    rw [← wholeEdge_eq hi hi']
    exact v.active i (hi'.trans_le (Damping.Waits.middle_mono _ _ _ hj))
  · intro j hj i hi hi' q hq
    exact v.passive i (hi'.trans_le (Damping.Waits.middle_mono _ _ _ hj)) q
      (by rwa [wholeEdge_eq hi hi'])
  · exact fun j => tolerance_le_cutoff f.ready f.exponent j.val
  · exact fun _ => le_rfl

theorem FrequencyBudget.prefix_family
    (f : FrequencyBudget a R α M H T B C (ups γ R a M) S W k J)
    (v : ∀ n, CentralPrefix (4*(n+1)) J t E α f.ready.toSchedule F hb hβ hT hd)
    (ht : 0 < t) (hM : 1 ≤ M) (hMH : M ≤ H) (hEH : E ≤ H) (hHβ : 1 ≤ H*β)
    (hB : β + H + 1 ≤ B) (hTB : T ≤ B) (hMC : M + 4 ≤ C) (hHC : 2 * H ≤ C)
    (hcap : ∀ i, F.windows.hi i ≤ M * Damping.Waits.freq R a i.1)
    (hact : ∀ m i, i ∈ activeAt m → F.windows.hi i ≤ M * Damping.Waits.freq R a (m/4))
    {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η)
    (hstart : ∀ i : Label, 1 ≤ i.1 → i ≠ (1,.F) → ∀ᶠ n in atTop, ∀ hi : i ∈ (v n).K,
      let z := (v n).nodes.base 0 ⟨i,hi⟩
      z.1 ^ 2 + z.2 ^ 2 ≤ (A * Real.exp (-η * W (i.1-1))) ^ 2) :
    PrefixFamily F hβ E (totalLossFactor H T J * total a R (ups γ R a M) W)
      (Unified.Join.envelope (passiveFactor H T) α S) W := by
  have hn (n : ℕ) : 0 < 4*(n+1) := by omega
  choose P hI h₀ using fun n =>
    f.prefix (v n) (hn n) hM hMH hEH hHβ hB hTB hMC hHC hcap hact
  refine ⟨d,hd,1,edgeLower R a t,edgeLower_pos f.ready.toSchedule ht,
    P,A,hA,η,hη,?_⟩
  refine prepared_of_seed (J := fun n => (v n).K)
    (z := fun n => (v n).nodes.seed (F.truncatedLaw hβ hd (v n).K) β (v n).low (v n).θ)
    hI h₀ ?_
  intro i hi hf
  filter_upwards [hstart i hi hf] with n h
  intro hk
  rw [(v n).base_seed (hn n) ⟨i,hk⟩ hi hf]
  exact h hk

end Kirchhoff.Weights.Cluster
