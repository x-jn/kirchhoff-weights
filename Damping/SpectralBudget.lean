module

public import Damping.SpectralBounds
public import Unified.JoinTail

@[expose] public section

/-!
# Uniform initial loads on every finite subset of labels

The active centre may be large, since it has zero excess weight.
The other centres and all the dispersions are paid for by one
summable moment counted twice, once for each label per generation.
-/

noncomputable section
namespace Damping.Clusters.Narrow

open MeasureTheory Set Filter Kirchhoff.Cascade Kirchhoff.Weights.Cluster
open Kirchhoff.Terminal.GaussianMajorant (summable_labels tsum_labels)
open Damping.Waits (freq cutoff)
open Kirchhoff.Unified
open scoped Topology

variable {a R α H : ℝ} {V S W : ℕ → ℝ} {k : ℕ}
  {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem initial_le_twice (hs : Stage.Ready a R α V S W k) (hα : α ≤ R)
    (I : Finset Label) (m : ℕ) (z : I → Pair)
    (hz : ∀ i : I, i.val ∉ activeAt m → ‖z i‖ ≤ cutoff α S i.val.1) :
    initialBudget (fun j : I => edgeWeight R a m j.val)
      (fun j => tolerance (freq R a j.val.1)) z ≤
    2 * ∑ i ∈ I, Stage.moment a R α S 2 2 i.1 := by
  rw [initialBudget, ← Finset.sum_coe_sort I (fun i => Stage.moment a R α S 2 2 i.1),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hw := edgeWeight_le hs.scale hs.growth.le m j.val
  have hsq := pow_le_pow_left₀ (zero_le_one.trans hw.1) hw.2 2
  have ht : tolerance (freq R a j.val.1) ^ 2 ≤ cutoff α S j.val.1 ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (tolerance_le_cutoff hs hα j.val) _
  rw [Stage.moment,Real.rpow_two,two_mul]
  refine add_le_add ?_ (mul_le_mul hsq ht (sq_nonneg _) (sq_nonneg _))
  by_cases hj : j.val ∈ activeAt m
  · rw [excess,edgeWeight_active hj,one_pow,sub_self,zero_mul]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_le_mul ((sub_le_self _ zero_le_one).trans hsq)
    (pow_le_pow_left₀ (norm_nonneg _) (hz j hj) _) (sq_nonneg _) (sq_nonneg _)

theorem edgeInitial (h : Stage.Family a 𝒰 𝒮 ℋ) (hα : 0 < α) (k : ℕ)
    (hH : 0 ≤ H) (T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ I : Finset Label, ∀ m : ℕ, ∀ z : I → Pair,
      (∀ i : I, i.val ∉ activeAt m → ‖z i‖ ≤ cutoff α (𝒮 R) i.val.1) →
      Damping.Arcs.boost H T * (Damping.Arcs.ceiling H *
        (4 * initialBudget (fun j : I => edgeWeight R a m j.val)
          (fun j => tolerance (freq R a j.val.1)) z)) ≤ 1 := by
  have hb : 0 ≤ Damping.Arcs.boost H T := by unfold Damping.Arcs.boost; positivity
  have hc : 0 ≤ Damping.Arcs.ceiling H := hH.trans (Damping.Arcs.ceiling_ge hH)
  obtain ⟨hs,ht⟩ := h.moments hα 2 (show (0:ℝ) < 2 by norm_num)
  have hh := ((((ht.const_mul 2).const_mul 2).const_mul 4).const_mul
    (Damping.Arcs.ceiling H)).const_mul (Damping.Arcs.boost H T)
  simp only [mul_zero] at hh
  filter_upwards [h.ready hα k, eventually_ge_atTop α,hs,hh.eventually_le_const zero_lt_one]
    with R hR hr hsum hsmall I m z hz
  have hp := hR.moment_nonneg α 2 2
  rw [← tsum_labels hsum hp] at hsmall
  refine le_trans ?_ hsmall
  apply mul_le_mul_of_nonneg_left _ hb
  apply mul_le_mul_of_nonneg_left _ hc
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact (initial_le_twice hR hr I m z hz).trans (mul_le_mul_of_nonneg_left
    ((summable_labels hsum hp).sum_le_tsum I fun i _ => hp i.1) zero_le_two)

end Damping.Clusters.Narrow
