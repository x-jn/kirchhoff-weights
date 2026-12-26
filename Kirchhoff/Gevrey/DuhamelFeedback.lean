module

public import Kirchhoff.Gevrey.DuhamelTransfer

@[expose] public section

/-!
# Passive square-sum variation for distinct trial arcs

The data may be extended by zero to any common finite index set. Only
weighted first differences enter, with one label frequency in the
coefficient-feedback term.
-/

noncomputable section

namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade
open Cascade.PassiveTransfer (transfer)
open Cascade.Gluing (Pair)

variable {M T ρ δ R t : ℝ} {c b : ℝ → ℝ}

/-- Comparison separates data differences from changes in the coefficient.
The bound holds also for zero inputs. -/
theorem Control.pair_diff (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ) (hr : 0 ≤ ρ)
    {p q : Pair} (hq : ‖q‖ ≤ R) (ht : t ∈ Icc 0 T) :
    ‖transfer c ρ 0 t p - transfer b ρ 0 t q‖ ≤
      growth M T * ‖p - q‖ + growth M T ^ 2 * ρ * δ * R := by
  have h₀ := left_mem_Icc.mpr hc.time
  have he := (abs_nonneg _).trans (hδ t ht)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (transfer c ρ 0 t q) _).trans
  apply add_le_add
  · rw [← map_sub]
    exact hc.apply_bound ρ h₀ ht _
  · let A := transfer c ρ 0 t - transfer b ρ 0 t
    exact (A.le_opNorm q).trans (mul_le_mul (hc.coeff_diff hb hδ hr h₀ ht)
      hq (norm_nonneg _) (by positivity))

def cost (M T : ℝ) : ℝ :=
  2 * growth M T * (growth M T + growth M T ^ 2)

theorem cost_nonneg (M T : ℝ) : 0 ≤ cost M T := by
  have := growth_nonneg M T
  unfold cost
  positivity

/-- Both the position-square and velocity-square differences have a
dimension-free estimate. -/
theorem Control.square_diff (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ)
    (P : Pair →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖) (hr : 0 ≤ ρ)
    {p q : Pair} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (ht : t ∈ Icc 0 T) :
    |P (transfer c ρ 0 t p) ^ 2 - P (transfer b ρ 0 t q) ^ 2| ≤
      cost M T * (R * ‖p - q‖ + ρ * R ^ 2 * δ) := by
  have h₀ := left_mem_Icc.mpr hc.time
  have hg := growth_nonneg M T
  have he := (abs_nonneg _).trans (hδ t ht)
  have hR := (norm_nonneg _).trans hp
  have h₁ := (hP _).trans ((hc.apply_bound ρ h₀ ht p).trans
    (mul_le_mul_of_nonneg_left hp hg))
  have h₂ := (hP _).trans ((hb.apply_bound ρ h₀ ht q).trans
    (mul_le_mul_of_nonneg_left hq hg))
  apply (Freeze.abs_sq_sub_bound h₁ h₂).trans
  rw [← map_sub]
  have hdist := (hP _).trans (hc.pair_diff (p := p) hb hδ hr hq ht)
  apply (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * (growth M T * R))).trans
  unfold cost
  nlinarith only [show 0 ≤ 2 * growth M T ^ 3 * R * ‖p-q‖ by positivity,
    show 0 ≤ 2 * growth M T ^ 2 * ρ * R^2 * δ by positivity]

theorem Control.feedback_proj {ι : Type*} (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ)
    (P : Pair →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    (I : Finset ι) (ρ : ι → ℝ) (p q : ι → Pair) (R : ι → ℝ)
    (hp : ∀ i ∈ I, ‖p i‖ ≤ R i) (hq : ∀ i ∈ I, ‖q i‖ ≤ R i)
    (hr : ∀ i ∈ I, 0 ≤ ρ i) (ht : t ∈ Icc 0 T) :
    |(∑ i ∈ I, P (transfer c (ρ i) 0 t (p i)) ^ 2) -
      (∑ i ∈ I, P (transfer b (ρ i) 0 t (q i)) ^ 2)| ≤
    cost M T * ((∑ i ∈ I, R i * ‖p i - q i‖) + (∑ i ∈ I, ρ i * (R i)^2) * δ) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi =>
    hc.square_diff hb hδ P hP (hr i hi) (hp i hi) (hq i hi) ht

theorem Control.feedback {ι : Type*} (hc : Control M T c) (hb : Control M T b)
    (hδ : ∀ u ∈ Icc 0 T, |c u - b u| ≤ δ)
    (I : Finset ι) (ρ : ι → ℝ) (p q : ι → Pair) (R : ι → ℝ)
    (hp : ∀ i ∈ I, ‖p i‖ ≤ R i) (hq : ∀ i ∈ I, ‖q i‖ ≤ R i)
    (hr : ∀ i ∈ I, 0 ≤ ρ i) (ht : t ∈ Icc 0 T) :
    |(∑ i ∈ I, (transfer c (ρ i) 0 t (p i)).1 ^ 2) -
      (∑ i ∈ I, (transfer b (ρ i) 0 t (q i)).1 ^ 2)| ≤
    cost M T * ((∑ i ∈ I, R i * ‖p i - q i‖) + (∑ i ∈ I, ρ i * (R i)^2) * δ) :=
  hc.feedback_proj hb hδ (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun z => (coords z).1)
    I ρ p q R hp hq hr ht

theorem Control.small_feedback {ι : Type*} {ε D : ℝ}
    (hc : Control M T c) (hb : Control M T b)
    (I : Finset ι) (ρ : ι → ℝ) (p q : ι → Pair) (R : ι → ℝ)
    (hp : ∀ i ∈ I, ‖p i‖ ≤ R i) (hq : ∀ i ∈ I, ‖q i‖ ≤ R i)
    (hr : ∀ i ∈ I, 0 ≤ ρ i)
    (hA : cost M T * (∑ i ∈ I, R i * ‖p i - q i‖) ≤ ε * D)
    (hB : cost M T * (∑ i ∈ I, ρ i * (R i)^2) ≤ ε) :
    ∀ U : ℝ, 0 ≤ U → (∀ s ∈ Icc 0 T, |c s - b s| ≤ U) →
      ∀ u ∈ Icc 0 T,
      |(∑ i ∈ I, (transfer c (ρ i) 0 u (p i)).1 ^ 2) -
        (∑ i ∈ I, (transfer b (ρ i) 0 u (q i)).1 ^ 2)| ≤ ε * (D + U) := by
  intro U hU hδ u hu
  apply (hc.feedback hb hδ I ρ p q R hp hq hr hu).trans
  rw [mul_add,mul_add,← mul_assoc]
  exact add_le_add hA (mul_le_mul_of_nonneg_right hB hU)

/-- At the initial point no oscillator growth constant is needed. -/
theorem initial_square_sum {ι : Type*} (P : Pair →L[ℝ] ℝ) (hP : ∀ z, |P z| ≤ ‖z‖)
    (I : Finset ι) (p q : ι → Pair) (R : ι → ℝ)
    (hp : ∀ i ∈ I, ‖p i‖ ≤ R i) (hq : ∀ i ∈ I, ‖q i‖ ≤ R i) :
    |(∑ i ∈ I, P (p i) ^ 2) - (∑ i ∈ I, P (q i) ^ 2)| ≤
    2 * (∑ i ∈ I, R i * ‖p i - q i‖) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (Freeze.abs_sq_sub_bound ((hP _).trans (hp i hi)) ((hP _).trans (hq i hi))).trans
  rw [← map_sub,← mul_assoc]
  have := (norm_nonneg _).trans (hp i hi)
  exact mul_le_mul_of_nonneg_left (hP _) (by positivity)

end Kirchhoff.Gevrey.Duhamel
