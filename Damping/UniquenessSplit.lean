module

public import Damping.UniquenessRecenter

@[expose] public section

/-!
# Splitting a limiting family of actual packets into centres and deviations

On each parameter ball the operation is bounded in the sup norm. The
same subsequence works for both components. At the initial time a flat
packet has zero deviation on the entire ball.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Weights Kirchhoff.Weights.Cluster Damping.SpectralTail
open scoped Topology

variable {ι Y H α : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))


theorem split_distance (f g : Curves (Balls β γ d r)) (i : ι) :
    dist (mark f i) (mark g i) + dist (deviation f i) (deviation g i) ≤ 3 * dist (f i) (g i) := by
  have he : deviation f i - deviation g i = deviation (f-g) i := by
    apply ContinuousMap.ext
    intro q
    change (f i q - mark f i) - (g i q - mark g i) =
      (f i q - g i q) - (mark f i-mark g i)
    abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, he]
  exact mark_bound (f-g) i

theorem split_limit {J : Set ℝ} {l : Filter α}
    {G : α → ℝ → Curves (Balls β γ d r)} {g : ℝ → Curves (Balls β γ d r)}
    (hg : ∀ i, ContinuousOn (fun t => g t i) J)
    (hG : ∀ i, TendstoUniformlyOn (fun n t => G n t i) (fun t => g t i) l J) :
    (∀ i, ContinuousOn (fun t => mark (g t) i) J) ∧
    (∀ i, ContinuousOn (fun t => deviation (g t) i) J) ∧
    (∀ i, TendstoUniformlyOn (fun n t => mark (G n t) i) (fun t => mark (g t) i) l J) ∧
    (∀ i, TendstoUniformlyOn (fun n t => deviation (G n t) i)
      (fun t => deviation (g t) i) l J) := by
  have hmark (i : ι) : ContinuousOn (fun t => mark (g t) i) J :=
    (ContinuousMap.evalCLM ℝ (origin β γ d r i)).continuous.comp_continuousOn (hg i)
  have hdist (i : ι) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in l, ∀ t ∈ J, dist (mark (g t) i) (mark (G n t) i) +
        dist (deviation (g t) i) (deviation (G n t) i) < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hG i) (ε/3) (by positivity)]
      with n hn t ht
    have ht' : dist (g t i) (G n t i) < ε/3 := by simpa only [dist_comm] using hn t ht
    exact (split_distance (g t) (G n t) i).trans_lt (by linarith)
  refine ⟨hmark,?_,?_,?_⟩
  · exact fun i => (hg i).sub (ContinuousMap.continuous_const'.comp_continuousOn (hmark i))
  · intro i
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hdist i ε hε] with n hn t ht
    exact (le_add_of_nonneg_right dist_nonneg).trans_lt (hn t ht)
  intro i
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hdist i ε hε] with n hn t ht
  exact (le_add_of_nonneg_left dist_nonneg).trans_lt (hn t ht)

theorem deviation_zero {g : Curves (Balls β γ d r)}
    (h : ∀ i, ∃ z : Pair, ∀ q, g i q = z) :
    deviation g = 0 := by
  funext i
  obtain ⟨z,hz⟩ := h i
  apply ContinuousMap.ext
  intro q
  change g i q - g i (origin β γ d r i) = 0
  rw [hz,hz,sub_self]

end Damping.Clusters.Narrow
