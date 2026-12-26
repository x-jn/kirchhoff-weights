module

public import Weights.DCBumpSequence

@[expose] public section

/-!
# Uniform passage to all derivative orders

Each order has its own start index and summable error majorant.
All limits are derivatives of the same function.
-/

noncomputable section

namespace Kirchhoff.Weights.DCBump

open Filter
open scoped Topology ContDiff

theorem exists_uniform_of_dist {u : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
    (hs : Summable d) (N : ℕ) (hu : ∀ n ≥ N, ∀ x, dist (u n x) (u (n+1) x) ≤ d n) :
    ∃ v, TendstoUniformly u v atTop := by
  let w (n : ℕ) := u (n+N)
  let b (n : ℕ) := d (n+N)
  have hb : Summable b := (summable_nat_add_iff N).mpr hs
  have hw (x : ℝ) (n : ℕ) : dist (w n x) (w n.succ x) ≤ b n := by
    simpa [w, b, show n.succ + N = n + N + 1 by omega] using hu (n+N) (by omega) x
  have hc (x : ℝ) : ∃ y, Tendsto (fun n => w n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable b (hw x) hb)
  choose v hv using hc
  refine ⟨v, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_sum_nat_add b).eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (K+N)] with n hn x
  obtain ⟨m,rfl⟩ : ∃ m, n = m + N := ⟨n-N, by omega⟩
  rw [dist_comm]
  refine (dist_le_tsum_of_dist_le_of_tendsto b (hw x) hb (hv x) m).trans_lt ?_
  simpa only [Set.mem_ofPred_eq, add_comm m] using hK m (by omega)

variable {a L : ℕ → ℝ} {f : ℝ → ℝ}

theorem seq_smooth_limit (hf : Continuous f) (ha : ∀ n, 0 < a n) (hs : Summable a)
    (h₀ : ∀ x, |f x| ≤ L 0) (hL : ∀ n, L n / a n ≤ L (n+1)) :
    ∃ F : ℝ → ℝ, TendstoUniformly (seq a f) F atTop ∧ ContDiff ℝ ∞ F ∧
      ∀ p x, |iteratedDeriv p F x| ≤ L p := by
  have he (p : ℕ) : ∃ G, TendstoUniformly
      (fun n => iteratedDeriv p (seq a f n)) G atTop :=
    exists_uniform_of_dist (hs.mul_left (L (p+1))) (p+1)
      (fun n hn => seq_difference hf ha h₀ hL n p hn)
  choose G hG using he
  have hd (p : ℕ) (x : ℝ) : HasDerivAt (G p) (G (p+1) x) x := by
    refine hasDerivAt_of_tendstoUniformly (hG (p+1)) ?_ (hG p).tendsto_at x
    filter_upwards [eventually_gt_atTop p] with n hn y
    rw [iteratedDeriv_succ]
    exact ((contDiff_nat_iff_iteratedDeriv.mp (seq_contDiff hf a n)).2 p hn y).hasDerivAt
  have hiter (p : ℕ) : iteratedDeriv p (G 0) = G p := by
    induction p with
    | zero => exact iteratedDeriv_zero
    | succ p ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext (fun x => (hd p x).deriv)
  refine ⟨G 0, by simpa only [iteratedDeriv_zero] using hG 0, ?_, ?_⟩
  · apply contDiff_of_differentiable_iteratedDeriv
    intro p _
    rw [hiter]
    exact fun x => (hd p x).differentiableAt
  · intro p x
    rw [hiter]
    apply le_of_tendsto ((hG p).tendsto_at x).abs
    filter_upwards [eventually_ge_atTop p] with n hn
    exact seq_bound hf ha h₀ hL n p hn x

end Kirchhoff.Weights.DCBump
