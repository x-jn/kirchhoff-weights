module

public import Weights.DCBumpLimit
public import Weights.DCDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Non-quasi-analyticity on the odd periodic subspace

Finite reciprocal quotient sum gives a nonzero real odd periodic
Roumieu function flat at zero. The construction uses neither logarithmic
convexity nor a growth condition beyond that sum.
-/

noncomputable section

namespace Kirchhoff.Weights

open Filter
open scoped Topology ContDiff

namespace DCBump

def ramp (t : ℝ) := min 1 (max 0 (4*t - 1))

def seed (x : ℝ) := ramp (Real.sin x) - ramp (-Real.sin x)

theorem ramp_mem (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem ramp_zero {t : ℝ} (ht : t ≤ 1/4) : ramp t = 0 := by
  rw [ramp, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem ramp_one {t : ℝ} (ht : 1/2 ≤ t) : ramp t = 1 :=
  min_eq_left (le_trans (by linarith) (le_max_right _ _))

theorem seed_continuous : Continuous seed := by
  unfold seed ramp
  fun_prop

theorem seed_bound (x : ℝ) : |seed x| ≤ 1 := by
  obtain ⟨hx, hx'⟩ := ramp_mem (Real.sin x)
  obtain ⟨hy, hy'⟩ := ramp_mem (-Real.sin x)
  rw [seed]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem seed_odd (x : ℝ) : seed (-x) = -seed x := by
  simp only [seed, Real.sin_neg, neg_neg, neg_sub]

theorem seed_periodic : Function.Periodic seed (2 * Real.pi) := by
  intro x
  rw [seed, seed, Real.sin_add_two_pi]

theorem seed_zero (x : ℝ) (hx : |x - 0| ≤ 1/4) : seed x = 0 := by
  rw [sub_zero] at hx
  obtain ⟨hl, hu⟩ := abs_le.mp (Real.abs_sin_le_abs.trans hx)
  rw [seed, ramp_zero hu, ramp_zero (by linarith), sub_zero]

theorem seed_one (x : ℝ) (hx : |x - Real.pi / 2| ≤ 1/4) : seed x = 1 := by
  have h := (Real.abs_sin_sub_sin_le _ _).trans hx
  rw [Real.sin_pi_div_two] at h
  have hl := (abs_le.mp h).1
  rw [seed, ramp_one (by linarith), ramp_zero (by linarith), sub_zero]

theorem smooth_seed {a L : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hs : Summable a)
    (ht : ∑' n, a n ≤ 1/8) (h₀ : L 0 = 1) (hL : ∀ n, L n / a n ≤ L (n+1)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Function.Periodic F (2 * Real.pi) ∧
      (∀ x, F (-x) = -F x) ∧ (∀ p x, |iteratedDeriv p F x| ≤ L p) ∧
      (∀ p, iteratedDeriv p F 0 = 0) ∧ F (Real.pi / 2) = 1 := by
  have hinit (x : ℝ) : |seed x| ≤ L 0 := h₀.symm ▸ seed_bound x
  obtain ⟨F, hu, hc, hb⟩ := seq_smooth_limit seed_continuous ha hs hinit hL
  have he (x y c : ℝ) (hp : ∀ z, |z-x| ≤ 1/4 → seed z = c)
      (hy : |y-x| ≤ 1/8) : F y = c := by
    apply tendsto_nhds_unique (hu.tendsto_at y)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    symm
    apply seq_plateau ha hp
    have hsum := (hs.sum_le_tsum (Finset.range n) (fun i _ => (ha i).le)).trans ht
    linarith
  refine ⟨F, hc, ?_, ?_, hb, ?_, he _ _ _ seed_one (by norm_num)⟩
  · intro x
    apply tendsto_nhds_unique (hu.tendsto_at (x + 2 * Real.pi))
    exact (hu.tendsto_at x).congr'
      (Eventually.of_forall fun n => (seq_periodic seed_periodic a n x).symm)
  · intro x
    apply tendsto_nhds_unique (hu.tendsto_at (-x))
    exact (hu.tendsto_at x).neg.congr'
      (Eventually.of_forall fun n => (seq_odd seed_odd a n x).symm)
  · have hz : F =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0:ℝ) < 1/8 by norm_num)] with y hy
      exact he _ _ _ seed_zero (by simpa [Metric.mem_ball, Real.dist_eq] using
        (le_of_lt (Metric.mem_ball.mp hy)))
    intro p
    rw [hz.iteratedDeriv_eq p]
    simp

end DCBump

/-- A counterexample to quasi-analyticity inside the real odd periodic class.
The same function obeys the derivative bounds at all orders. -/
theorem dc_flat_bump (M : ℕ → ℝ) (hM0 : M 0 = 1) (hpos : ∀ k, 0 < M k)
    (hsum : Summable (fun k : ℕ => M k / M (k+1))) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Function.Periodic F (2 * Real.pi) ∧
      (∀ x, F (-x) = -F x) ∧
      (∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ k x, |iteratedDeriv k F x| ≤ C * B^k * M k) ∧
      (∀ k, iteratedDeriv k F 0 = 0) ∧ F (Real.pi / 2) = 1 := by
  let S := ∑' k, M k / M (k+1)
  let B := 8 * (S+1)
  let a := fun k => (M k / M (k+1)) / B
  let L := fun k => B^k * M k
  have hS : 0 ≤ S := tsum_nonneg (fun k => div_nonneg (hpos k).le (hpos (k+1)).le)
  have hB : 0 < B := by unfold B; positivity
  have ha (k : ℕ) : 0 < a k := div_pos (div_pos (hpos k) (hpos _)) hB
  have hs : Summable a := hsum.div_const B
  have ht : ∑' k, a k ≤ 1/8 := by
    unfold a
    rw [tsum_div_const, div_le_iff₀ hB]
    change S ≤ 1/8 * B
    unfold B
    linarith
  have hL (n : ℕ) : L n / a n ≤ L (n+1) := by
    apply le_of_eq
    have h := hpos n
    have h' := hpos (n+1)
    unfold L a
    rw [pow_succ]
    field_simp
  obtain ⟨F, hF, hp, ho, hb, hz, hn⟩ :=
    DCBump.smooth_seed ha hs ht (show L 0 = 1 by simp [L, hM0]) hL
  exact ⟨F, hF, hp, ho, ⟨B, 1, hB, zero_lt_one, by simpa [L] using hb⟩, hz, hn⟩

/-- The nonzero witness already lies in the odd periodic subspace. -/
theorem DCSequence.not_quasiAnalytic_of_summable {M : ℕ → ℝ} (hM : DCSequence M)
    (hsum : Summable (fun k : ℕ => M k / M (k+1))) : ¬ QuasiAnalytic M := by
  obtain ⟨F, hc, hp, ho, ⟨B, C, hB, hC, hb⟩, hz, hn⟩ :=
    dc_flat_bump M hM.zero hM.pos hsum
  intro h
  have he := h F ⟨hc, hp, ho⟩ ⟨B, hB, C, hC, hb⟩ ⟨0, hz⟩ (Real.pi / 2)
  exact one_ne_zero (hn.symm.trans he)

end Kirchhoff.Weights
