module

public import Damping.SpectralCentral
public import Damping.SpectralScheduled
public import Weights.ClusterSchedule
public import Weights.ClusterBridge

@[expose] public section

/-!
# From finite scalar matching to an operator example

All auxiliary bounds are set before taking the large-scale limit.
The total loss factor, the time bound and the passive envelope are
conclusions of the finite estimates.
-/

noncomputable section
namespace Damping.Clusters

open Set MeasureTheory Filter Kirchhoff.Cascade
open Kirchhoff.Weights.Cluster (eventual_frequency_budget passiveFactor totalLossFactor)
open Damping.Waits (Admissible)
open Kirchhoff.Unified

variable {Y V : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ φ : ℝ → ℝ}
    {a M L θ : ℝ} {k K : ℕ} {Ω₀ : Label → ℝ}

theorem CentralAt.scheduled {C₀ : ℝ} (h : CentralAt U ω γ φ a M L k K Ω₀ C₀)
    (ha : 1 < a) (hM : 1 ≤ M) (had : Admissible γ φ a M θ k) :
    ScheduledAt U ω γ φ a M L k K Ω₀ C₀ := by
  obtain ⟨α,β,E,t,T,J,hα,hb,hβ,hE,ht,hT,hc⟩ := h
  let H := max M (max E (1 / β))
  have hMH : M ≤ H := le_max_left _ _
  have hEH : E ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hHβ : 1 ≤ H * β :=
    (div_le_iff₀ hb).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hH := (zero_le_one.trans hM).trans hMH
  let B := max T (β + H + 1)
  let C := max (M + 4) (2 * H)
  have hPF : 0 ≤ passiveFactor H T :=
    add_nonneg (Damping.Arcs.factor_nonneg (hH.trans (Damping.Arcs.ceiling_ge hH)) T)
      zero_le_one
  have hbudget := eventual_frequency_budget (Stage.Family.of_admissible ha had)
    hα hH M T B C K J
  refine ⟨α,passiveFactor H T,β,E,totalLossFactor H T J,hα,hPF,hb,hβ,hE,?_⟩
  refine (hc.and_eventually hbudget).mono ?_
  intro R hR S W Z r hs c hnear N hN
  obtain ⟨d,hd,v,A,hA,η,hη,hstart⟩ := hR.1 hs c hnear N hN
  exact hR.2.prefix_family v ht hM hMH hEH hHβ
    (le_max_right _ _) (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
    hN.cap hN.active hA hη hstart

theorem CentralConstruction.scheduled (h : CentralConstruction U ω γ φ a M L k K Ω₀)
    (ha : 1 < a) (hM : 1 ≤ M) (had : Admissible γ φ a M θ k) :
    ScheduledConstruction U ω γ φ a M L k K Ω₀ := by
  exact fun C₀ hC₀ => (h C₀ hC₀).scheduled ha hM had

end Damping.Clusters
