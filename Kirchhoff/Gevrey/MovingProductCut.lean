module

public import Kirchhoff.Gevrey.MovingProductDepth
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section

/-!
# Exact nominal comparison and fixed-depth limits

The comparison uses the nominal half of the same unbounded length.
For hyperbolic halves the correction is the identity. For elliptic
halves it is a rotation through the excess of the total observed angle
over the nominal angle sum.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingProduct

open Cascade Cascade.Products Cascade.HalfStay Cascade.Directions
open MovingSpectrum Finset Filter
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {H : ι → Half} {d : Data}

/-- Reference with exactly the same return count. -/
def reference (d : Data) (h : Half) : Half := ⟨h.count, d.A, d.flight⟩

@[simp] theorem reference_count (d : Data) (h : Half) : (reference d h).count = h.count := rfl

theorem W_ref (v : Valid d) (h : Half) (j : ℕ) :
    (reference d h).W d j = d.target := by
  simp [Half.W, reference, mul_adjugate (v.det j)]

theorem b_ref (v : Valid d) (h : Half) : (reference d h).b d = fun _ => d.limit.b := by
  funext j
  rw [Half.b, W_ref v, root_limit v]

theorem signed_ref (v : Valid d) (h : Half) :
    (reference d h).signed d = d.limit.scaled d h.count := by
  have eq : divisor (fun _ => d.limit.b) 0 h.count = d.limit.b ^ h.count := by
    simp [divisor]
  rw [Half.signed, Half.factors, b_ref v, Limit.scaled, Data.physical]
  split
  · rw [backwards_scaled, reference_count, eq, ← inv_pow]
    exact ContinuousLinearMap.ext (fun x => map_smul d.flight _ (backwards d.A 0 h.count x))
  · rw [segment_scaled, reference_count, eq, ← inv_pow]
    rfl

def angleSum (h : Half) (d : Data) (n : ℕ) :=
  ∑ j ∈ range n, Elliptic.angle (h.W d j)

theorem angle_ref (v : Valid d) (h : Half) (n : ℕ) :
    angleSum (reference d h) d n = n * Elliptic.angle d.U := by
  simp [angleSum, W_ref v, angle_target v]

/-- This single phase accounts for both halves when they are multiplied
at a mark. The present definition applies to just one half. -/
def shift (d : Data) (h : Half) :=
  h.phase d - h.count * Elliptic.angle d.U

def adjust (d : Data) (h : Half) : Op :=
  if d.hyper then 1 else Elliptic.turn (Elliptic.J d.target) (shift d h)

theorem adjust_bound (d : Data) (h : Half) :
    ‖adjust d h‖ ≤ 1 + ‖Elliptic.J d.target‖ := by
  unfold adjust
  split
  · rw [norm_one]; exact le_add_of_nonneg_right (norm_nonneg _)
  · exact Elliptic.norm_turn_le _ _

namespace Family

variable (h : Family l d H)

include h

theorem ref : Family l d (reference d ∘ H) where
  valid := h.valid
  count := h.count
  det := Eventually.of_forall fun _ j _ => h.valid.det j
  close := fun _ hε => Eventually.of_forall fun _ j _ =>
    show ‖d.A j - d.A j‖ ≤ _ by simpa using hε.le
  flight := fun _ => tendsto_const_nhds
  tv := by
    have ht := h.nominal_sum.const_mul 2
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · exact fun _ => sum_nonneg fun _ _ => norm_nonneg _
    · exact fun _ => variation_le d.A d.target _ _

theorem fixedA (j : ℕ) : Tendsto (fun i => (H i).A j) l (𝓝 (d.A j)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.close (ε/2) (half_pos hε), h.count.eventually (eventually_ge_atTop (j+1))]
    with i ha hi
  rw [dist_eq_norm]
  exact (ha j hi).trans_lt (half_lt_self hε)

theorem fixedW (j : ℕ) : Tendsto (fun i => (H i).W d j) l (𝓝 d.target) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.closeW (half_pos hε)] with i hi
  rw [dist_eq_norm]
  exact (hi j).trans_lt (half_lt_self hε)

theorem fixed_factor (j : ℕ) :
    Tendsto (fun i => (H i).factors d j) l (𝓝 ((root d.target)⁻¹ • d.A j)) := by
  have hr := (parameters_smooth (nonparabolic h.valid)).1.continuousAt.tendsto.comp (h.fixedW j)
  exact (hr.inv₀ (MovingSpectrum.root_ne_zero _)).smul (h.fixedA j)

theorem fixed_product (n : ℕ) :
    Tendsto (fun i => segment ((H i).factors d) 0 n) l
      (𝓝 (segment (fun j => (root d.target)⁻¹ • d.A j) 0 n)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih => exact (h.fixed_factor (0+n)).mul ih

theorem fixed_angle (n : ℕ) :
    Tendsto (fun i => angleSum (H i) d n) l (𝓝 (n * Elliptic.angle d.U)) := by
  have ht := tendsto_finsetSum (range n) (fun j _ =>
    continuous_angle.continuousAt.tendsto.comp (h.fixedW j))
  simpa only [Function.comp_def, angleSum, angle_target h.valid, sum_const, card_range,
    nsmul_eq_mul] using ht

theorem shallow_angle :
    Tendsto (fun z => angleSum (H z.2) d z.1 - z.1 * Elliptic.angle d.U)
      (deep l) (𝓝 0) := by
  apply Tendsto.curry (f := fun (n : ℕ) i => angleSum (H i) d n - (n:ℝ) * Elliptic.angle d.U)
  apply Eventually.of_forall
  intro n
  simpa using (h.fixed_angle n).sub_const ((n:ℝ) * Elliptic.angle d.U)

theorem shallow_diff :
    Tendsto (fun z => shallow d (sampleAt H z) -
      shallow d (sampleAt (reference d ∘ H) z)) (deep l) (𝓝 0) := by
  apply Tendsto.curry (f := fun n i => segment ((H i).factors d) 0 n -
    segment ((reference d (H i)).factors d) 0 n)
  exact Eventually.of_forall (fun n => by simpa using (h.fixed_product n).sub (h.ref.fixed_product n))

theorem shallow_bounded :
    IsBoundedUnder (· ≤ ·) (deep l) (norm ∘ (fun z => shallow d (sampleAt H z))) := by
  obtain ⟨B,_,hb⟩ := h.interior_bounded
  refine ⟨B, eventually_map.mpr ?_⟩
  filter_upwards [h.depth_le, (deep_snd l).eventually hb] with z hz hi
  exact hi 0 z.1 (by simpa using hz)

theorem tail_bounded :
    IsBoundedUnder (· ≤ ·) (deep l) (norm ∘ (fun z => tail d (sampleAt H z))) := by
  obtain ⟨B,_,hb⟩ := h.interior_bounded
  refine ⟨B, eventually_map.mpr ?_⟩
  filter_upwards [h.depth_le, (deep_snd l).eventually hb] with z hz hi
  exact hi z.1 ((H z.2).count-z.1) (Nat.add_sub_of_le hz).le

end Family
end Kirchhoff.Gevrey.MovingProduct
