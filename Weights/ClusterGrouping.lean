module

public import Weights.ClusterJoin
public import Weights.ClusterTube

@[expose] public section

/-!
# Grouping local flights into whole edges

The number of intermediate sections may depend on the chosen waits.
The lower bound on the first flight gives a lower bound for an entire
edge. The bound on the total time uses the same sum as the history.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset

theorem locate_flight {τ : ℕ → ℝ} {m n : ℕ} {t : ℝ}
    (hmn : m ≤ n) (ht : t ∈ Set.Ico (τ m) (τ n)) :
    ∃ i, m ≤ i ∧ i < n ∧ t ∈ Set.Ico (τ i) (τ (i+1)) := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hmn] at ht
    exact False.elim (ht.2.not_ge ht.1)
  | succ n ih =>
    rcases hmn.eq_or_lt with h | h
    · rw [h] at ht
      exact False.elim (ht.2.not_ge ht.1)
    rcases le_or_gt (τ n) t with htn | htn
    · exact ⟨n,Nat.le_of_lt_succ h,Nat.lt_succ_self n,htn,ht.2⟩
    obtain ⟨i,hi,hj,hu⟩ := ih (Nat.le_of_lt_succ h) ⟨ht.1,htn⟩
    exact ⟨i,hi,Nat.lt_succ_of_lt hj,hu⟩

namespace Candidate

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T B C : ℝ} {ρ : ℕ → ℝ} {N : ℕ}
  {hβ : 0 ≤ β} {hp : ∀ i, dissipative ν (phase σ r (ρ i))} {hT : 0 ≤ T}
  {low : ℕ → ι} {θ : ℕ → ℝ} {w : Candidate σ r}

theorem Scale.clock (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T) :
    w.times hβ hp hT low θ N ≤ 1 := by
  refine le_trans ?_ s.total
  refine sum_le_sum ?_
  intro i hi
  have hb : B ≤ 2 * B^2 := by nlinarith [s.one]
  rw [mul_comm (ρ i)]
  exact mul_le_mul_of_nonneg_right
    (((w.duration_mem hβ hp hT low θ i).2.trans s.time).trans hb) (s.unit i (mem_range.mp hi)).le

theorem Agreement.times_mono (u : w.Agreement hβ hp hT low θ N)
    (hρ : ∀ i < N, 0 < ρ i) {m n : ℕ} (hm : m ≤ n) (hn : n ≤ N) :
    w.times hβ hp hT low θ m ≤ w.times hβ hp hT low θ n := by
  induction n with
  | zero => exact le_of_eq (congrArg _ (Nat.eq_zero_of_le_zero hm))
  | succ n ih =>
    rcases hm.eq_or_lt with h | h
    · rw [h]
    exact (ih (Nat.le_of_lt_succ h) (Nat.le_of_succ_le hn)).trans (u.time_step hρ hn).le

theorem Agreement.whole_step {χ : ℕ → ℕ} (u : w.Agreement hβ hp hT low θ (χ N))
    (hρ : ∀ i < χ N, 0 < ρ i) (hχ : StrictMono χ)
    {j : ℕ} (hj : j < N) {δ : ℝ} (hd : δ ≤ ρ (χ j) * w.duration hβ hp hT low θ (χ j)) :
    w.times hβ hp hT low θ (χ j) + δ ≤ w.times hβ hp hT low θ (χ (j+1)) := by
  refine le_trans ?_ (u.times_mono hρ (hχ (Nat.lt_succ_self j)) (hχ.monotone hj))
  rw [times_step]
  exact add_le_add le_rfl hd

end Candidate
end Kirchhoff.Weights.Cluster
