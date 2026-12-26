module

public import Weights.ClusterTrace
public import Damping.UniquenessPiecewise

@[expose] public section

/-!
# Restoring physical time on a matched candidate

The prescribed coordinates at each node determine the actual packet
data on both adjoining flights. After restoring the time variable we
obtain a single curve on the full closed interval, including its exact
initial profile and terminal energy.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster.Candidate

open Set MeasureTheory Finset

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T : ℝ} {ρ : ℕ → ℝ}
  (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
  (low : ℕ → ι) (θ : ℕ → ℝ) (w : Candidate σ r)

def times (n : ℕ) : ℝ := ∑ i ∈ range n, ρ i * w.duration hβ hp hT low θ i

@[simp] theorem times_zero : w.times hβ hp hT low θ 0 = 0 := by simp [times]

theorem times_step (i : ℕ) :
    w.times hβ hp hT low θ (i+1) = w.times hβ hp hT low θ i +
      ρ i * w.duration hβ hp hT low θ i := sum_range_succ _ _

/-- Matching of the finite-dimensional variables and the crossing signs. -/
structure Agreement (N : ℕ) : Prop where
  duration_pos : ∀ i < N, 0 < w.duration hβ hp hT low θ i
  sign : ∀ i ≤ N, (θ i)^2 = 1
  margin : ∀ i ≤ N, w.margin hβ hp hT low θ i
  position : ∀ i < N, (w.base (i+1) (low (i+1))).1 =
    (central (w.arrival hβ hp hT low θ i) (low (i+1))).1
  other : ∀ i < N, ∀ j, j ≠ low (i+1) →
    w.base (i+1) j = central (w.arrival hβ hp hT low θ i) j
  budget : ∀ i < N, w.value (i+1) + w.spent hβ hp hT low θ i = w.value i
  crossing : ∀ i < N, ‖w.errors hβ hp hT low θ (i+1) (low (i+1))‖ ≤
    θ (i+1) * (central (w.arrival hβ hp hT low θ i) (low (i+1))).2

variable {hβ hp hT low θ w} {N : ℕ}

namespace Agreement

theorem joins (u : w.Agreement hβ hp hT low θ N) :
    ∀ i < N, w.arrival hβ hp hT low θ i = w.trajectory hβ hp hT low θ (i+1) 0 :=
  (w.realizes hβ hp hT low θ u.duration_pos u.sign u.margin u.position u.other
    u.budget u.crossing).2

theorem node_energy (u : w.Agreement hβ hp hT low θ N) (i : ℕ) (hi : i ≤ N) :
    energy ν β 0 (w.trajectory hβ hp hT low θ i 0) = w.value i :=
  w.trajectory_energy hβ hp hT low θ i (u.sign i hi) ((sq_nonneg _).trans (u.margin i hi))

theorem time_step (u : w.Agreement hβ hp hT low θ N)
    (hρ : ∀ i < N, 0 < ρ i) {i : ℕ} (hi : i < N) :
    w.times hβ hp hT low θ i < w.times hβ hp hT low θ (i+1) := by
  rw [times_step]
  exact lt_add_of_pos_right _ (mul_pos (hρ i hi) (u.duration_pos i hi))

theorem local_time (_u : w.Agreement hβ hp hT low θ N)
    (hρ : ∀ i < N, 0 < ρ i) {i : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Icc (w.times hβ hp hT low θ i) (w.times hβ hp hT low θ (i+1))) :
    (t - w.times hβ hp hT low θ i) / ρ i ∈ Icc 0 (w.duration hβ hp hT low θ i) := by
  refine ⟨div_nonneg (sub_nonneg.mpr ht.1) (hρ i hi).le, (div_le_iff₀' (hρ i hi)).mpr ?_⟩
  rw [times_step] at ht
  exact sub_le_iff_le_add'.mpr ht.2

theorem physical (u : w.Agreement hβ hp hT low θ N)
    (hN : 0 < N) (hρ : ∀ i < N, 0 < ρ i) :
    ∃ W : ℝ → Packets σ r, OnArc ν β (phase σ r 1) W (Icc 0 (w.times hβ hp hT low θ N)) ∧
      (∀ i < N, ∀ t ∈ Icc (w.times hβ hp hT low θ i) (w.times hβ hp hT low θ (i+1)),
        W t = w.trajectory hβ hp hT low θ i ((t - w.times hβ hp hT low θ i) / ρ i)) ∧
      (∀ j q, W 0 j q = w.seed ν β low θ j) ∧
      energy ν β 0 (W 0) = w.value 0 ∧
      energy ν β 0 (W (w.times hβ hp hT low θ N)) = w.value N := by
  cases N with
  | zero => exact False.elim (Nat.lt_irrefl _ hN)
  | succ n =>
    obtain ⟨W,hw,ht⟩ := Damping.Clusters.concatenate_arcs
      (Z := w.trajectory hβ hp hT low θ) (w.times_zero hβ hp hT low θ) hρ u.duration_pos
      (fun i _ => w.times_step hβ hp hT low θ i)
      (fun i _ => (w.trajectory_solves hβ hp hT low θ i).mono
        (Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ i).2))
      (fun i hi => u.joins i (Nat.lt_succ_of_lt hi))
    have h0 : W 0 = w.trajectory hβ hp hT low θ 0 0 := by
      simpa only [times_zero,sub_self,zero_div] using ht 0 hN _ (left_mem_Icc.mpr
        (u.time_step hρ hN).le)
    have hn : W (w.times hβ hp hT low θ (n+1)) =
        w.trajectory hβ hp hT low θ (n+1) 0 := by
      have hi : n < n+1 := Nat.lt_succ_self n
      rw [ht n hi _ (right_mem_Icc.mpr (u.time_step hρ hi).le),times_step,
        add_sub_cancel_left,mul_div_cancel_left₀ _ (hρ n hi).ne']
      exact u.joins n hi
    refine ⟨W,hw,ht,?_,?_,?_⟩
    · intro j q
      rw [h0, trajectory_initial, state_zero, errors_zero, assemble_apply]
      exact add_zero _
    · rw [h0,u.node_energy _ hN.le]
    · rw [hn,u.node_energy _ le_rfl]

end Agreement

end Kirchhoff.Weights.Cluster.Candidate
