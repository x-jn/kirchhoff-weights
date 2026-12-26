module

public import Kirchhoff.Cascade.PassiveRoute
public import Kirchhoff.Cascade.Neighborhood
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# Passive tails from the finite modal flow

Geometric errors at section crossings propagate over a whole marked period
by local Lipschitz dependence of the finite modal flow. This controls the
coefficient at the same fractional time, accounting for the error in the
individual duration as well as in the initial state. Backward crossings
are compared to a full period in reverse orientation.
-/

noncomputable section

namespace Kirchhoff.Cascade.ModalTail

open Set Metric Modal PassiveTransfer PassiveRoute Factors
open scoped ContDiff NNReal Topology

variable {ι : Type*} [Fintype ι] {β : ℝ} {h : ι → ℝ}
    {z y : State ι} {τ : ℕ → ℝ} {s t T : ℝ}

/-- The limiting duration is signed according to the direction of indexing. -/
def Returns (β : ℝ) (h : ι → ℝ) (z y : State ι) (τ : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
    (∀ n : ℕ, ‖flow β h z (τ n) - y‖ ≤ C * q^n) ∧
    (∀ n : ℕ, |τ (n+1) - τ n - T| ≤ C * q^n)

theorem profile_lipschitz (β : ℝ) (h : ι → ℝ) (y : State ι) (B : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun p : State ι × ℝ => profile β h p.1 p.2)
      (closedBall (y, 0) B) := by
  have hf : ContDiff ℝ ∞ (fun p : State ι × ℝ => profile β h p.1 p.2) := by
    have he : ContDiff ℝ ∞ (fun p : State ι × ℝ => (((β,h),p.1),p.2)) := by fun_prop
    exact (contDiff_coeff β ∞).comp (contDiff_flow_joint.comp he)
  exact hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

/-- Advancing from the two nearby cut states for nearby signed durations
gives uniform control throughout a return. The constant is independent
of the number of returns subsequently retained. -/
theorem Returns.approaches (hr : Returns β h z y τ (t - s))
    (hy : flow β h y s = y) :
    Approaches (profile β h z) τ (profile β h y) s t := by
  obtain ⟨C, q, hC, hq, hq', hz, ht⟩ := hr
  obtain ⟨K, hK⟩ := profile_lipschitz β h y (C + |t-s|)
  have hK' : 0 ≤ (K : ℝ) := K.coe_nonneg
  refine ⟨max C (K * C), q, hC.trans (le_max_left _ _), hq, hq',
    fun n => (ht n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq n)),
    fun n u hu => ?_⟩
  let A := (flow β h z (τ n), (τ (n+1) - τ n) * u)
  let B := (y, (t - s) * u)
  have hAB : dist A B ≤ C * q^n := by
    rw [Prod.dist_eq]
    apply max_le
    · rw [dist_eq_norm]
      exact hz n
    · change dist ((τ (n+1) - τ n) * u) ((t - s) * u) ≤ _
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans (ht n)
  have hb : dist B (y, (0 : ℝ)) ≤ |t-s| := by
    rw [Prod.dist_eq]
    apply max_le
    · exact (dist_self y).le.trans (abs_nonneg _)
    · change dist ((t - s) * u) 0 ≤ _
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hu.2
  have ha : A ∈ closedBall (y, (0 : ℝ)) (C + |t-s|) :=
    mem_closedBall.mpr ((dist_triangle A B _).trans
      (add_le_add (hAB.trans (mul_le_of_le_one_right hC (pow_le_one₀ hq hq'.le))) hb))
  have hb' : B ∈ closedBall (y, (0 : ℝ)) (C + |t-s|) :=
    mem_closedBall.mpr (hb.trans (le_add_of_nonneg_left hC))
  have he := (hK.dist_le_mul A ha B hb').trans (mul_le_mul_of_nonneg_left hAB hK')
  rw [Real.dist_eq, ← mul_assoc] at he
  rw [profile, profile, flow_add, flow_add, hy]
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq n))

theorem Returns.past (hr : Returns β h z y τ (-T))
    (hy : Function.Periodic (flow β h y) T) :
    Approaches (profile β h z) τ (profile β h y) T 0 := by
  have hret : flow β h y T = y := by simpa only [zero_add, flow_zero] using hy 0
  apply Returns.approaches _ hret
  rwa [zero_sub]

theorem Returns.future (hr : Returns β h z y τ T) :
    Approaches (profile β h z) τ (profile β h y) 0 T := by
  apply Returns.approaches _ (flow_zero β h y)
  rwa [sub_zero]

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- The coefficient on the marked motion is unchanged by inserting
zero coordinates from the larger active union. -/
theorem lifted_profile (j : κ ↪ ι) {g : κ → ℝ} (hj : ∀ i, h (j i) = g i)
    (β : ℝ) (a : State κ) :
    profile β h (liftState j a) = profile β g a := by
  funext u
  rw [profile, profile, flow_lift j hj, coeff_liftState]

/-- Different source and target embeddings are allowed, including a
switch of the mode removed from the active union. -/
theorem piece_regular {g : κ → ℝ} {k : ν → ℝ} {x : State κ} {w : State ν}
    {L R : ℕ → ℝ} {S : ℝ} (j : κ ↪ ι) (l : ν ↪ ι)
    (hj : ∀ i, h (j i) = g i) (hl : ∀ i, h (l i) = k i)
    (hβ : 0 < β) (hS : 0 < S) (hT : 0 < T) (hp : Function.Periodic (flow β g x) S)
    (hL : Returns β h z (liftState j x) L (-S))
    (hR : Returns β h z (liftState l w) R T) :
    Piece.Regular ⟨profile β g x, S, profile β k w, T, profile β h z, L, R⟩ := by
  have hg := hL.past (periodic_lift j hj hp)
  have hk := hR.future
  rw [lifted_profile j hj] at hg
  rw [lifted_profile l hl] at hk
  exact ⟨profile_continuous β _ _, profile_continuous β _ _, hS, hT,
    fun r _ => profile_pos hβ _ _ r, fun r _ => profile_pos hβ _ _ r,
    profile_continuous β _ _, profile_pos hβ _ _,
    ⟨β + energy β z / β, profile_bound hβ h z⟩, hg, hk⟩

/-- A shift of origin affects neither the modal states nor the lengths
of the returns. -/
theorem Returns.translate (hr : Returns β h z y τ T) (a : ℝ) :
    Returns β h (flow β h z a) y (fun n => τ n - a) T := by
  obtain ⟨C, q, hC, hq, hq', hz, ht⟩ := hr
  refine ⟨C, q, hC, hq, hq', fun n => ?_, fun n => ?_⟩
  · rw [← flow_add, add_sub_cancel]
    exact hz n
  · rw [sub_sub_sub_cancel_right]
    exact ht n

/-- Cutting farther into a tail multiplies its geometric error by the
corresponding extra power of the contraction. -/
theorem Returns.shift (hr : Returns β h z y τ T) (k : ℕ) :
    Returns β h z y (fun n => τ (k+n)) T := by
  obtain ⟨C, q, hC, hq, hq', hz, ht⟩ := hr
  refine ⟨C * q^k, q, by positivity, hq, hq', fun n => ?_, fun n => ?_⟩
  · rw [mul_assoc, ← pow_add]
    exact hz (k+n)
  · rw [mul_assoc, ← pow_add]
    exact ht (k+n)

theorem lift_norm_sub_le (j : ι ↪ κ) (z y : State ι) :
    ‖liftState j z - liftState j y‖ ≤ ‖z - y‖ := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    by_cases hk : k ∈ range j
    · obtain ⟨i, rfl⟩ := hk
      simp only [Prod.fst_sub, Pi.sub_apply, liftState_fst]
      exact (norm_le_pi_norm (z.1 - y.1) i).trans (norm_fst_le (z-y))
    · simp only [Prod.fst_sub, Pi.sub_apply, liftState_fst_zero _ _ hk, sub_self, norm_zero]
      exact norm_nonneg _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    by_cases hk : k ∈ range j
    · obtain ⟨i, rfl⟩ := hk
      simp only [Prod.snd_sub, Pi.sub_apply, liftState_snd]
      exact (norm_le_pi_norm (z.2 - y.2) i).trans (norm_snd_le (z-y))
    · simp only [Prod.snd_sub, Pi.sub_apply, liftState_snd_zero _ _ hk, sub_self, norm_zero]
      exact norm_nonneg _

/-- An unchanged-support connection may be embedded by inserting the
identically zero third pair. -/
theorem Returns.lift (hr : Returns β h z y τ T) (j : ι ↪ κ) {H : κ → ℝ}
    (hj : ∀ i, H (j i) = h i) :
    Returns β H (liftState j z) (liftState j y) τ T := by
  obtain ⟨C, q, hC, hq, hq', hz, ht⟩ := hr
  refine ⟨C, q, hC, hq, hq', fun n => ?_, ht⟩
  rw [flow_lift j hj]
  exact (lift_norm_sub_le _ _ _).trans (hz n)

/-- The same tail in a different time unit has unchanged states and
reciprocally rescaled return lengths. -/
theorem Returns.dilate (hr : Returns β h z y τ T) {d : ℝ} (hd : d ≠ 0) :
    Returns β (d • h) z y (fun n => τ n / d) (T / d) := by
  obtain ⟨C, q, hC, hq, hq', hz, ht⟩ := hr
  refine ⟨max C (C / |d|), q, hC.trans (le_max_left _ _), hq, hq', fun n => ?_, fun n => ?_⟩
  · rw [flow_dilate, mul_div_cancel₀ _ hd]
    exact (hz n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq _))
  · dsimp only
    rw [← sub_div, ← sub_div, abs_div]
    refine (div_le_div_of_nonneg_right (ht n) (abs_nonneg _)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq _)

end Kirchhoff.Cascade.ModalTail
