module

public import Damping.TransferFastArc
public import Damping.TransferProduct

@[expose] public section

/-!
# Accumulating the fast action and all internal jumps

There is no jump at the terminal index and no fictitious arc there.
The backward estimate follows from area preservation, which is exact
for the reduced transfer even when the schedule changes units.
-/

noncomputable section
namespace Damping.Transfer

open Kirchhoff Kirchhoff.Cascade Kirchhoff.Cascade.Products
open Kirchhoff.Cascade.PassiveTransfer (Pair Op)
open Kirchhoff.Weights.Old (Area Controlled length length_nonneg length_sq
  norm_sq_le sq_le_norm_sq)
open Finset Real

theorem flow_segment {T : ℕ → Op} {s t : ℕ} (hst : s ≤ t) :
    flow T s t = segment T s (t-s) := by
  induction t, hst using Nat.le_induction with
  | base => rw [Nat.sub_self, flow_self, segment_zero]
  | succ t ht ih =>
    rw [flow_succ T ht, ih, show t+1-s = t-s+1 by omega, segment_succ, Nat.add_sub_of_le ht]

theorem flow_area {T : ℕ → Op} {s t : ℕ} (hst : s ≤ t)
    (h : ∀ u ∈ Ico s t, Area (T u)) : Area (flow T s t) := by
  induction t, hst using Nat.le_induction with
  | base => rw [flow_self]; exact fun _ _ => rfl
  | succ t ht ih =>
    have h₀ := ih (fun u hu => h u (Ico_subset_Ico le_rfl (Nat.le_succ t) hu))
    have h₁ := h t (mem_Ico.mpr ⟨ht,Nat.lt_succ_self t⟩)
    rw [flow_succ T ht]
    intro z w
    exact (h₁ _ _).trans (h₀ z w)

namespace Arc

variable {A : Arc} {M k ρ σ : ℝ}

theorem Valid.area (h : A.Valid M k) (ρ : ℝ) : Area (reduced k A.period ρ) := by
  intro z w
  rw [reduced_apply, reduced_apply, shear_area (-k)]
  rw [period, shifted_eq, Weights.Old.Period.U_physical
    (show Continuous (fun u => A.c u-k^2) from h.cont.sub continuous_const)]
  exact (Weights.Old.area_transfer (show Continuous (fun u => A.c u-k^2) from
    h.cont.sub continuous_const) _ _ _ _ _).trans (shear_area k z w)

def step (A : ℕ → Arc) (ρ : ℕ → ℝ) (k : ℝ) (u : ℕ) :=
  reduced k (A u).period (ρ u)

def nodeLoss (A : ℕ → Arc) (ρ : ℕ → ℝ) (t u : ℕ) :=
  if u+1 < t then (A u).jump (A (u+1)) (ρ u) (ρ (u+1)) else 0

def totalCost (A : ℕ → Arc) (ρ : ℕ → ℝ) (M : ℝ) (s t : ℕ) :=
  rate M * (∑ u ∈ Ico s t, (ρ u)⁻¹) + price M * ∑ u ∈ Ico s t, nodeLoss A ρ t u

section

variable {a : ℕ → Arc} {f : ℕ → ℝ} {s t : ℕ}

theorem energy_path (hm : 0 < M) (hk : |k| ≤ 1) (hst : s < t)
    (ha : ∀ u ∈ Ico s t, (a u).Valid M k) (hf : ∀ u ∈ Ico s t, threshold M ≤ f u)
    (z : Pair) :
    M⁻¹/6 * Weights.Old.sq (flow (step a f k) s t z) ≤
      Real.exp (totalCost a f M s t) * (9*M/2 * Weights.Old.sq z) := by
  let w := fun u => flow (step a f k) s u z
  let F := fun u => if u = t then
      (a (t-1)).energy k (f (t-1)) (a (t-1)).duration (w u)
    else (a u).energy k (f u) 0 (w u)
  let G := fun u => (a u).energy k (f u) (a u).duration (w (u+1))
  have hs : ∀ u ∈ Ico s t, G u ≤ Real.exp (rate M * (f u)⁻¹) * F u := by
    intro u hu
    have he : w (u+1) = step a f k u (w u) := by
      unfold w
      rw [flow_succ _ (mem_Ico.mp hu).1]
      rfl
    rw [show F u = (a u).energy k (f u) 0 (w u) by
      unfold F; rw [ite_eq_right (mem_Ico.mp hu).2.ne]]
    unfold G
    rw [he]
    exact (ha u hu).transfer_bound hm hk (hf u hu) (w u)

  have hj : ∀ u ∈ Ico s t, F (u+1) ≤ Real.exp (price M * nodeLoss a f t u) * G u := by
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu
    by_cases h : u+1 < t
    · have hn : u+1 ∈ Ico s t := mem_Ico.mpr ⟨by omega,h⟩
      unfold F nodeLoss
      rw [ite_eq_right h.ne, ite_eq_left h]
      exact (ha u hu).node (ha _ hn) hm hk (hf u hu) (f (u+1)) (w (u+1))
    · have he : u+1=t := by omega
      unfold F nodeLoss G
      rw [ite_eq_left he, ite_eq_right h, mul_zero, Real.exp_zero, one_mul,
        show t-1=u by omega]
  have he := accumulate hst.le hs hj
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at he
  have hu : t-1 ∈ Ico s t := mem_Ico.mpr ⟨by omega,by omega⟩
  have hv : s ∈ Ico s t := mem_Ico.mpr ⟨le_rfl,hst⟩
  have h₀ : w s = z := by unfold w; rw [flow_self]; rfl
  have h₁ : M⁻¹/6 * Weights.Old.sq (flow (step a f k) s t z) ≤ F t := by
    unfold F
    rw [ite_eq_left rfl]
    exact ((ha _ hu).compare hm hk (hf _ hu) (ha _ hu).finish _).1
  have h₂ : F s ≤ 9*M/2 * Weights.Old.sq z := by
    unfold F
    rw [ite_eq_right hst.ne, h₀]
    exact ((ha _ hv).compare hm hk (hf _ hv) (ha _ hv).start _).2
  exact h₁.trans (he.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le))

end

theorem euclidean_upper (z : Pair) : length z ≤ 2*‖z‖ := by
  apply (sq_le_sq₀ (length_nonneg _) (by positivity)).mp
  rw [length_sq, mul_pow]
  exact (sq_le_norm_sq z).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem euclidean_lower (z : Pair) : ‖z‖ ≤ length z := by
  apply (sq_le_sq₀ (norm_nonneg _) (length_nonneg _)).mp
  rw [length_sq]
  exact norm_sq_le z

theorem controlled_of_energy {T : Op} {δ : ℝ} (hm : 0 < M)
    (ha : Area T) (h : ∀ z, M⁻¹/6 * Weights.Old.sq (T z) ≤
      Real.exp δ * (9*M/2 * Weights.Old.sq z)) :
    Controlled (32*M * Real.exp (δ/2)) T := by
  let C := 8*M * Real.exp (δ/2)
  have hc : 0 ≤ C := by unfold C; positivity
  have h₀ (z : Pair) : ‖T z‖ ≤ C * ‖z‖ := by
    have h₁ := mul_le_mul_of_nonneg_left (h z) (show 0 ≤ 6*M by positivity)
    rw [← mul_assoc (6*M), show 6*M * (M⁻¹/6) = 1 by field_simp, one_mul] at h₁
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    refine (norm_sq_le _).trans (h₁.trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sq_le_norm_sq z) (by positivity))
      (Real.exp_pos _).le) (by positivity)) ?_
    unfold C
    rw [mul_pow, mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves]
    linarith only [show 0 ≤ M^2 * Real.exp δ * ‖z‖^2 by positivity]

  have hv : ‖T‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hc h₀
  have h₁ (z : Pair) : ‖T z‖ ≤ 2*C*‖z‖ :=
    (h₀ z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h₂ (z : Pair) : ‖z‖ ≤ 2*C*‖T z‖ := ha.control hv z
  have h₃ (x y : Pair) (hxy : ‖x‖ ≤ 2*C*‖y‖) : length x ≤ 4*C * length y := by
    have h₄ := hxy.trans (mul_le_mul_of_nonneg_left (euclidean_lower y) (by positivity))
    linarith only [euclidean_upper x, h₄]
  rw [show 32*M*Real.exp (δ/2) = 4*C by unfold C; ring]
  exact ⟨by positivity,
    fun z => (h₁ z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun z => (h₂ z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun z => h₃ _ _ (h₁ z), fun z => h₃ _ _ (h₂ z)⟩

theorem fast_product {a : ℕ → Arc} {f : ℕ → ℝ} {s t : ℕ}
    (hm : 1 ≤ M) (hk : |k| ≤ 1) (hst : s ≤ t)
    (ha : ∀ u ∈ Ico s t, (a u).Valid M k) (hf : ∀ u ∈ Ico s t, threshold M ≤ f u) :
    Controlled (32*M * Real.exp (totalCost a f M s t / 2))
      (segment (step a f k) s (t-s)) := by
  rw [← flow_segment hst]
  rcases hst.eq_or_lt with rfl | hst
  · rw [flow_self]
    refine Controlled.one.mono ?_
    simp only [totalCost, Ico_self, sum_empty, mul_zero, add_zero, zero_div,
      Real.exp_zero, mul_one]
    linarith
  · have hp := zero_lt_one.trans_le hm
    exact controlled_of_energy hp (flow_area hst.le (fun u hu => (ha u hu).area (f u)))
      (energy_path hp hk hst ha hf)

end Arc

end Damping.Transfer
