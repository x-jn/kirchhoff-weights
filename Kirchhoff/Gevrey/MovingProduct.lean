module

public import Kirchhoff.Gevrey.MovingProductTail

@[expose] public section

/-!
# Half-stay products with moving multipliers and accumulated angles

The comparison is between the actual normalized product and Xu's
nominal connecting product, corrected by the total angular displacement.
The attaching flight and the reversal on outgoing halves are included.
The limit is the actual-angle model used by the causal selection theorem.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open MovingSpectrum Finset Filter
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {H : ι → Half} {d : Data}

def block (d : Data) (h : Half) := segment (h.factors d) 0 h.count

theorem cut_block (d : Data) (h : Half) {D : ℕ} (hd : D ≤ h.count) :
    tail d (D,h) * shallow d (D,h) = block d h := by
  have he := segment_add (h.factors d) 0 D (h.count-D)
  rw [Nat.add_sub_of_le hd, Nat.zero_add] at he
  exact he.symm

/-- The correction acts on the end closest to the middle in chronological
order. The adjugate gives the correct orientation on the outgoing half. -/
def correct (d : Data) (h : Half) (P : Op) : Op :=
  if d.out then P * adjugate (adjust d h) else adjust d h * P

theorem correct_sub (d : Data) (h : Half) (P Q : Op) :
    correct d h (P-Q) = correct d h P - correct d h Q := by
  unfold correct
  split
  · rw [sub_mul]
  · rw [mul_sub]

theorem correct_bound (d : Data) (h : Half) (P : Op) :
    ‖correct d h P‖ ≤ (1 + ‖Elliptic.J d.target‖) * ‖P‖ := by
  unfold correct
  split
  · rw [mul_comm _ ‖P‖]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      ((norm_adjugate _).le.trans (adjust_bound d h)) (norm_nonneg _))
  · exact (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (adjust_bound d h) (norm_nonneg _))

/-- This is an exact equality for both spectral types. -/
theorem correct_factor (v : Valid d) (h : Half) :
    correct d h (d.limit.factor d h.count) = model d (h.phase d) := by
  by_cases hh : d.hyper
  · simp [correct, model, Limit.factor, adjust, hh]
  have hel := v.elliptic hh
  have hj := hel.J_sq finrank_euclideanSpace_fin
  by_cases ho : d.out
  · simp only [correct, Limit.factor, model, adjust, hh, ho, Data.target,
      ite_true, ite_false, turn_adj hel, hel.pow_eq finrank_euclideanSpace_fin]
    rw [mul_assoc, ← Elliptic.turn_add hj, shift, add_sub_cancel]
  · simp only [correct, Limit.factor, model, adjust, hh, ho, Data.target,
      ite_false, hel.pow_eq finrank_euclideanSpace_fin]
    rw [← mul_assoc, ← Elliptic.turn_add hj, shift, sub_add_cancel]

namespace Family

variable (h : Family l d H)
include h

theorem block_bounded :
    IsBoundedUnder (· ≤ ·) l (norm ∘ (fun i => block d (H i))) := by
  obtain ⟨B,_,hb⟩ := h.interior_bounded
  refine ⟨B, eventually_map.mpr ?_⟩
  filter_upwards [hb] with i hi
  exact hi 0 (H i).count (Nat.zero_add _).le

theorem block_diff :
    Tendsto (fun i => block d (H i) - adjust d (H i) * block d (reference d (H i)))
      l (𝓝 0) := by
  have h₁ := h.tail_diff.zero_mul_isBoundedUnder_le h.ref.shallow_bounded
  have h₂ := isBoundedUnder_le_mul_tendsto_zero h.tail_bounded h.shallow_diff
  have ht := h₁.add h₂
  rw [zero_add] at ht
  apply deep_tendsto_iff.mp
  apply ht.congr'
  filter_upwards [h.depth_le] with z hz
  dsimp only [sampleAt, Function.comp_apply]
  rw [sub_mul, mul_sub, mul_assoc, cut_block d (reference d (H z.2)) hz,
    cut_block d (H z.2) hz]
  abel

theorem signed_diff :
    Tendsto (fun i => (H i).signed d -
      correct d (H i) ((reference d (H i)).signed d)) l (𝓝 0) := by
  by_cases ho : d.out
  · have hf := (h.flight ho).sub_const d.flight
    rw [sub_self] at hf
    have hb : IsBoundedUnder (· ≤ ·) l
        (norm ∘ (fun i => adjugate (block d (H i)))) := by
      obtain ⟨B,hb⟩ := h.block_bounded
      refine ⟨B, eventually_map.mpr ?_⟩
      filter_upwards [eventually_map.mp hb] with i hi
      dsimp only [Function.comp_apply]
      rw [norm_adjugate]
      exact hi
    have h₁ := hf.zero_mul_isBoundedUnder_le hb
    have h₂ := (continuous_adjugate.continuousAt.tendsto.comp h.block_diff).const_mul d.flight
    rw [adjugate_zero, mul_zero] at h₂
    have ht := h₁.add h₂
    rw [zero_add] at ht
    apply ht.congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only [Function.comp_apply]
    rw [adjugate_sub, adjugate_prod, sub_mul, mul_sub, ← mul_assoc]
    simp only [correct, Half.signed, ite_eq_left ho, backwards, block]
    change _ = _ - d.flight * _ * _
    abel
  · simpa only [Half.signed, correct, ite_eq_right ho, block] using h.block_diff

theorem corrected_nominal :
    Tendsto (fun i => correct d (H i) ((reference d (H i)).signed d) -
      model d ((H i).phase d)) l (𝓝 0) := by
  have ht := (h.valid.fits.converges.comp h.count).norm.const_mul (1 + ‖Elliptic.J d.target‖)
  rw [norm_zero, mul_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
  intro i
  dsimp only [Function.comp_apply]
  rw [signed_ref h.valid, ← correct_factor h.valid, ← correct_sub]
  exact correct_bound ..

/-- Uniform half-product asymptotics, valid prior to phase selection.
The nominal rank-one limit is unchanged in the hyperbolic case. -/
theorem limit :
    Tendsto (fun i => (H i).signed d - model d ((H i).phase d)) l (𝓝 0) := by
  simpa only [sub_add_sub_cancel, zero_add] using h.signed_diff.add h.corrected_nominal

end Family

end Kirchhoff.Gevrey.MovingProduct
