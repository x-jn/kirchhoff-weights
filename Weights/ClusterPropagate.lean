module

public import Weights.ClusterConsumption

@[expose] public section

/-!
# Propagating the signed root through matched sections

At a stopped flight the actual energy gives the next discriminant.
Only the first node requires an independently checked energy reserve.
All later margins follow from the signed terminal velocity and the
history bound.
-/

noncomputable section

namespace Kirchhoff.Weights.Cluster

open Set MeasureTheory Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {σ : ι → Param} {r : ι → ℝ}
  {ν : ∀ j, Measure (Band (σ j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
  {β T B C : ℝ} {ρ : ℕ → ℝ} {N : ℕ}
  {hβ : 0 ≤ β} {hp : ∀ i, dissipative ν (phase σ r (ρ i))} {hT : 0 ≤ T}
  {low : ℕ → ι} {θ : ℕ → ℝ} {w : Candidate σ r}

theorem next_margin (l : ι) (z y : ι → Pair) (g : Packets σ r) {u E : ℝ}
    (he : energy ν β y g = E) (hu : u ^ 2 = 1)
    (hx : (z l).1 = (y l).1) (hz : ∀ j, j ≠ l → z j = y j)
    (hv : 3 * ‖g l‖ ≤ u * (y l).2) :
    (2 * ‖g l‖)^2 ≤ E - energy ν β (replaceV l z 0) g + (meanV ν l g)^2 := by
  have hp' : replaceV l z 0 = replaceV l y 0 := by
    funext j
    by_cases hj : j = l
    · subst j
      simp [replaceV,hx]
    simp [replaceV,hj,hz j hj]
  have hm := meanV_bound ν l g
  have hu' : |u| = 1 := by rw [← Real.sqrt_sq_eq_abs,hu,Real.sqrt_one]
  have hm' : |u * meanV ν l g| ≤ ‖g l‖ := by rw [abs_mul,hu',one_mul]; exact hm
  have hd : 2 * ‖g l‖ ≤ u * ((y l).2 + meanV ν l g) := by
    linarith only [hv,(abs_le.mp hm').1]
  have hs := pow_le_pow_left₀ (by positivity) hd 2
  rw [mul_pow u,hu,one_mul] at hs
  have he' := energy_replaceV ν l β y g (y l).2
  rw [replaceV_self] at he'
  rw [hp',← he,he']
  linarith only [hs]

namespace Candidate.Agreement

theorem value_le (u : w.Agreement hβ hp hT low θ N) (i : ℕ) (hi : i ≤ N) :
    w.value i ≤ w.value 0 := by
  rw [← u.drop hi]
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro j _
  have ht := w.duration_mem hβ hp hT low θ j
  exact ((w.trajectory_solves hβ hp hT low θ j).mono
    (Icc_subset_Icc_right ht.2)).loss_nonneg ht.1 (hp j)

theorem endpoint (u : w.Agreement hβ hp hT low θ N)
    (hd : 0 < w.duration hβ hp hT low θ N) :
    w.arrival hβ hp hT low θ N =
      assemble (central (w.arrival hβ hp hT low θ N)) (w.errors hβ hp hT low θ (N+1)) := by
  have h0 := w.trajectory_initial hβ hp hT low θ N
  rw [w.errors_eq hβ hp hT low θ N] at h0
  have hu := (w.trajectory_solves hβ hp hT low θ N).mono
    (Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ N).2)
  have ht := (w.realizes hβ hp hT low θ u.duration_pos u.sign u.margin u.position
    u.other u.budget u.crossing).1 N le_rfl
  have he := hu.end_packet (w.regular hβ hp hT low θ) hd (fun _ _ => rfl) h0
  have hc := hu.end_central (w.regular hβ hp hT low θ) hd (fun _ _ => rfl) h0
  unfold arrival
  rw [hc,errors_eq]
  rw [nextDeviation_eq (w.regular hβ hp hT low θ) (w.state hβ hp hT low θ N)
    (w.state hβ hp hT low θ 0) N (by rw [state_zero]; exact funext ht)] at he
  exact he

theorem advance (u : w.Agreement hβ hp hT low θ N)
    (hd : 0 < w.duration hβ hp hT low θ N)
    (hu : (θ (N+1))^2 = 1)
    (hx : (w.base (N+1) (low (N+1))).1 =
      (central (w.arrival hβ hp hT low θ N) (low (N+1))).1)
    (hz : ∀ j, j ≠ low (N+1) →
      w.base (N+1) j = central (w.arrival hβ hp hT low θ N) j)
    (he : w.value (N+1) + w.spent hβ hp hT low θ N = w.value N)
    (hv : 3 * ‖w.errors hβ hp hT low θ (N+1) (low (N+1))‖ ≤
      θ (N+1) * (central (w.arrival hβ hp hT low θ N) (low (N+1))).2) :
    w.margin hβ hp hT low θ (N+1) := by
  refine next_margin _ _ _ _ ?_ hu hx hz hv
  rw [← energy_assemble,← u.endpoint hd]
  have hb' := ((w.trajectory_solves hβ hp hT low θ N).mono
    (Icc_subset_Icc_right (w.duration_mem hβ hp hT low θ N).2)).energy_balance hd.le
  exact add_right_cancel ((hb'.trans (u.node_energy N le_rfl)).trans he.symm)

theorem of_sections
    (hβ : 0 ≤ β) (hp : ∀ i, dissipative ν (phase σ r (ρ i))) (hT : 0 ≤ T)
    (s : w.Scale (ν := ν) (β := β) (T := T) (ρ := ρ) low θ N B C)
    (hb : β + w.value 0 + 1 ≤ B)
    (hd : ∀ i < N, 0 < w.duration hβ hp hT low θ i)
    (hu : ∀ i ≤ N, (θ i)^2 = 1)
    (h0 : energy ν β (replaceV (low 0) (w.base 0) 0) 0 ≤ w.value 0)
    (hx : ∀ i < N, (w.base (i+1) (low (i+1))).1 =
      (central (w.arrival hβ hp hT low θ i) (low (i+1))).1)
    (hz : ∀ i < N, ∀ j, j ≠ low (i+1) →
      w.base (i+1) j = central (w.arrival hβ hp hT low θ i) j)
    (he : ∀ i < N, w.value (i+1) + w.spent hβ hp hT low θ i = w.value i)
    (hv : ∀ i < N, 3 * tolerance (r (low (i+1))) ≤
      θ (i+1) * (central (w.arrival hβ hp hT low θ i) (low (i+1))).2) :
    w.Agreement hβ hp hT low θ N := by
  suffices ∀ n ≤ N, w.Agreement hβ hp hT low θ n from this N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by simp,fun i h => hu i (h.trans (Nat.zero_le N)),?_,by simp,by simp,by simp,by simp⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    unfold Candidate.margin
    rw [errors_zero]
    rw [Pi.zero_apply,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (sub_nonneg.mpr h0) (sq_nonneg _)
  | succ n ih =>
    intro hn
    have u := ih (Nat.le_of_succ_le hn)
    have ha := s.controls hβ hp hT hn (by
      intro i hi
      rw [u.node_energy i (Nat.le_of_lt_succ hi)]
      exact le_trans (add_le_add (add_le_add le_rfl (u.value_le i (Nat.le_of_lt_succ hi)))
        le_rfl) hb)
    have ht (j : ι) : ‖w.errors hβ hp hT low θ (n+1) j‖ ≤ tolerance (r j) := by
      rw [errors_eq,state_zero]
      exact hsmall_sup (w.regular hβ hp hT low θ) ha
        (s.partial_cost hn) s.size (s.wide j) (s.centre j) (s.seed j)
    have hv' := (mul_le_mul_of_nonneg_left (ht (low (n+1)))
      (by norm_num : (0:ℝ) ≤ 3)).trans (hv n hn)
    refine ⟨fun i hi => hd i (hi.trans_le hn),fun i hi => hu i (hi.trans hn),?_,
      fun i hi => hx i (hi.trans_le hn),fun i hi => hz i (hi.trans_le hn),
      fun i hi => he i (hi.trans_le hn),?_⟩
    · intro i hi
      rcases hi.eq_or_lt with h | h
      · rw [h]
        exact u.advance (hd n hn) (hu _ hn) (hx n hn) (hz n hn) (he n hn) hv'
      exact u.margin i (Nat.le_of_lt_succ h)
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h | h
    · rw [h]
      exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 3)) hv'
    exact u.crossing i h

end Candidate.Agreement
end Kirchhoff.Weights.Cluster
