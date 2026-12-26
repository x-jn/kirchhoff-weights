module

public import Weights.ClusterClock
public import Weights.ClusterPrefix

@[expose] public section

/-!
# The prescribed finite-dimensional variables on a waiting schedule

A central prefix specifies only real section coordinates, energy
levels, outgoing counts and a time-of-flight rule. The equations in
the matching condition are imposed on the generated trajectories.
No packet-valued initial data or physical curve is supplied.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Kirchhoff.Cascade Damping.Clusters Damping.Clusters.Narrow
open Damping.Waits (freq ups middle cutoff)
open Kirchhoff.Unified.Stage (Schedule Allowed)

variable {a R α M E t H T β : ℝ} {S W Z : ℕ → ℝ} {k J N : ℕ}
  {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : V ≃ₗᵢ[ℝ] Lp ℝ 2 μ} {ω : Y → ℝ} {γ : ℝ → ℝ} {c d : Label → ℝ}

structure CentralPrefix (N J : ℕ) (t E α : ℝ) (hs : Schedule a R Z S W)
    (F : Narrow Label U ω γ c (fun i => freq R a i.1))
    (hb : 0 < β) (hβ : β ≤ 1) (hT : 0 ≤ T)
    (hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1)) where
  K : Finset Label
  p : ℕ → ℕ
  low : ℕ → K
  θ : ℕ → ℝ
  nodes : Candidate (centres β γ d K) (fun j => freq R a j.val.1)
  allowed : Allowed S W J p
  initial : nodes.value 0 = E
  agreement : nodes.Agreement hb.le
    (fun i => F.dissipative_truncated hβ hd K (timeUnit_pos hs p i).le) hT low θ
    (middle S W p N)
  first : ∀ m < N, t ≤ nodes.duration hb.le
    (fun i => F.dissipative_truncated hβ hd K (timeUnit_pos hs p i).le) hT low θ
    (middle S W p m)
  active : ∀ i < middle S W p N, (low i).val ∈ activeAt (wholeEdge S W p i)
  passive : ∀ i < middle S W p N, ∀ j : K, j.val ∉ activeAt (wholeEdge S W p i) →
    ‖nodes.base i j‖ ≤ cutoff α S j.val.1

namespace CentralPrefix

variable {hs : Schedule a R Z S W}
  {F : Narrow Label U ω γ c (fun i => freq R a i.1)}
  {hb : 0 < β} {hβ : β ≤ 1} {hT : 0 ≤ T}
  {hd : ∀ i, d i ∈ phaseWindow γ (c i) (freq R a i.1)}
  (v : CentralPrefix N J t E α hs F hb hβ hT hd)

theorem value_le (i : ℕ) (hi : i ≤ middle S W v.p N) : v.nodes.value i ≤ E := by
  induction i with
  | zero => exact v.initial.le
  | succ i ih =>
    have h := ((v.nodes.trajectory_solves hb.le
      (fun j => F.dissipative_truncated hβ hd v.K (timeUnit_pos hs v.p j).le)
      hT v.low v.θ i).mono (Icc_subset_Icc_right
        (v.nodes.duration_mem hb.le
          (fun j => F.dissipative_truncated hβ hd v.K (timeUnit_pos hs v.p j).le)
          hT v.low v.θ i).2)).loss_nonneg (v.agreement.duration_pos i hi).le
            (F.dissipative_truncated hβ hd v.K (timeUnit_pos hs v.p i).le)
    exact (le_add_of_nonneg_right h).trans
      ((v.agreement.budget i hi).trans_le (ih (Nat.le_of_succ_le hi)))

theorem initial_exclusion (i : Label) (hi : 1 ≤ i.1) (hf : i ≠ (1,.F)) :
    i ∉ activeAt 0 := by
  intro h
  simp only [activeAt,supportAt,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with (h | h) | (h | h)
  · subst i
    exact Nat.not_succ_le_zero _ hi
  · subst i
    exact Nat.not_succ_le_zero _ hi
  · exact hf h
  · subst i
    exact Nat.not_succ_le_zero _ hi

theorem base_seed (hN : 0 < N) (j : v.K) (hj : 1 ≤ j.val.1) (hf : j.val ≠ (1,.F)) :
    v.nodes.seed (F.truncatedLaw hβ hd v.K) β v.low v.θ j = v.nodes.base 0 j := by
  have h0 : middle S W v.p 0 = 0 := by simp [middle,Damping.Waits.nodeStart]
  have h₁ := Damping.Waits.middle_strictMono S W v.p hN
  have h₂ := Damping.Waits.middle_strictMono S W v.p (Nat.lt_succ_self 0)
  rw [h0] at h₁ h₂
  have he := wholeEdge_eq h0.le h₂
  have hx := v.active 0 h₁
  rw [he] at hx
  have hn : j ≠ v.low 0 := by
    intro h
    exact initial_exclusion _ hj hf (h.symm ▸ hx)
  simp [Candidate.seed,restored,replaceV,hn]

end CentralPrefix

end Kirchhoff.Weights.Cluster
