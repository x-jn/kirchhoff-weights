module

public import Damping.SpectralOldRate
public import Weights.ClusterCalendar
public import Unified.StageLossConstants

@[expose] public section

/-!
# Fixed choices and the single large-frequency threshold on the retained prefix

The secondary constant can be enlarged after all active and energy
radii have been chosen. The additional constraints on the scale are
eventual for the same fixed family of waits.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage

open Weights.Cluster Filter Cascade Damping.Waits
open Real

variable {b R α β H T B C P G E J δ η m L μ : ℝ}
  {U S W : ℕ → ℝ} {k K : ℕ}

theorem Loss.Moments.two (hm : Loss.Moments b R α L S) (hL : 2 ≤ L) :
    Loss.Moments b R α 2 S := by
  refine ⟨zero_le_two,hm.speed,?_⟩
  intro F
  have h := hm.scale F
  by_cases ht : 0 ≤ ∑ l ∈ F, Damping.Waits.freq R b l * cutoff α S l
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4)) ht).trans h
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge ht)).trans zero_le_one

theorem Loss.Compact.covers {κ : Loss.Compact} {q : Loss.Input}
    (hb : 0 < b) (hμ : 0 < μ) (hG : G ≤ q.L) :
    G ≤ κ.secondary q b μ := by
  refine hG.trans ((le_mul_of_one_le_right q.hL ?_).trans (le_max_left ..))
  exact le_add_of_nonneg_left (add_nonneg q.hJ (κ.radius_pos hb hμ).le)

def pastSize (H T L : ℝ) := max (max 1 T) (max (Damping.Arcs.ceiling H) L)

def pastBound (H T C L : ℝ) :=
  max (max 1 C) (4 * pastSize H T L ^ 2 * (1 + pastSize H T L))

structure PastBudget (b R α H T C L : ℝ) (U S W : ℕ → ℝ) (k K : ℕ) : Prop where
  ready : Ready b R α U S W k
  passive : Loss.Moments b R α 2 S
  threshold : 14 * pastBound H T C L ≤ R
  small : boxFactor b (pastBound H T C L) (Fintype.card Letter) R ≤ 1
  clock : ∀ p, Allowed S W K p → ∀ M,
    Budget b (pastBound H T C L) (timeUnit b R S W p)
      (weight b R α U S W p k M) (middle S W p M) (middle S W p M)

theorem pastBudget_eventually {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}
    (f : Family b 𝒰 𝒮 ℋ) (hα : 0 < α) (H T C L : ℝ) (k K : ℕ) :
    ∀ᶠ R in atTop, PastBudget b R α H T C L (𝒰 R) (𝒮 R) (ℋ R) k K := by
  have hP : 1 ≤ pastBound H T C L := (le_max_left ..).trans (le_max_left ..)
  filter_upwards [eventually_budget f hα hP k K (Fintype.card Letter),
    Loss.moments_ready f hα zero_le_two] with R h hm
  obtain ⟨hr,hR,hb,hc⟩ := h
  exact ⟨hr,hm,hR,hb,fun p hp M => hc p hp M _ ((middle_strictMono _ _ p) (Nat.lt_succ_self M)).le⟩

end Kirchhoff.Unified.Stage

